"""
Radar das Estatais — servidor local.

Por que isto existe: uma página HTML sozinha, aberta direto no navegador, NÃO consegue chamar
news.google.com via JavaScript — o navegador bloqueia isso por política de CORS (o Google não
libera chamada de página de outra origem para o feed dele). Por isso este servidor fica no
meio: a página HTML fala só com ele (mesma origem, sem problema de CORS), e ele é quem de fato
chama o Google por trás, a cada busca.

Como rodar:
    pip install fastapi uvicorn requests pandas openpyxl
    uvicorn radar_servidor:app --reload --port 8000
    abra http://localhost:8000 no navegador

Reaproveita exatamente a mesma lógica de busca/parsing/filtro do notebook
radar_estatais_protótipo_rss.ipynb — se corrigir algo lá, reflita aqui também.
"""

import concurrent.futures
import hashlib
import hmac
import os
import re
import time
import unicodedata
from datetime import datetime, timedelta, timezone
from email.utils import parsedate_to_datetime
from urllib.parse import quote
import xml.etree.ElementTree as ET

import pandas as pd
import requests
from fastapi import FastAPI, Query, Request
from fastapi.responses import FileResponse, HTMLResponse, JSONResponse, RedirectResponse
from fastapi.staticfiles import StaticFiles

# Por padrão, procura o CRM dentro da própria pasta do projeto, em dados/CRM_FGV.xlsx —
# assim funciona em qualquer máquina sem precisar editar caminho nem definir variável de
# ambiente. Se quiser usar outro arquivo/local, pode sobrescrever com a variável CAMINHO_CRM.
CAMINHO_CRM = os.environ.get(
    "CAMINHO_CRM",
    os.path.join(os.path.dirname(os.path.abspath(__file__)), "dados", "CRM_FGV.xlsx"),
)

# Quantas buscas rodam em paralelo (ver rodar_radar). Antes era um loop sequencial com 1s de
# pausa entre cada estatal — para ~44 estatais isso é ~44s só de pausa, fora o tempo de rede de
# cada chamada. Trocamos por um pool de threads: o número abaixo é um meio-termo deliberado
# entre "mais rápido" e "não bater agressivo demais no Google" — não testado contra o limite real
# de taxa do Google nesta sessão (sem acesso de rede ao news.google.com aqui). Se aparecerem
# muitos erros de requisição (timeouts, 429) numa rodada com todas as estatais, é sinal de que
# está alto demais: baixe para 4 ou 5.
#
# Subido de 8 para 16 em 2026-11-25: as 3 fontes globais novas (agência brasil, data center,
# além do gov.br que já existia) quase dobraram o número de chamadas por estatal (de ~2 pra ~4,
# 5 na Telebras), o que dobrou o tempo de uma rodada completa (~20s reportado pelo usuário).
# 16 é uma tentativa de compensar isso sem sair testando valor por valor — ainda É um chute,
# mesma ressalva de cima: se a rodada toda começar a dar muito erro de requisição, volte esse
# número pra 8 (ou teste 12 no meio do caminho) antes de desconfiar de outra coisa no código.
MAX_BUSCAS_PARALELAS = 16

# Experimental: "intitle:" é um operador do Google que restringe a busca ao TÍTULO do artigo,
# em vez do texto inteiro — documentado por fontes de terceiros especificamente pra este mesmo
# endpoint (news.google.com/rss/search?q=...), mas NÃO confirmado ao vivo nesta sessão (mesmo
# bloqueio de rede de sempre). Se funcionar, resolve na origem o problema de "empresa citada só
# no corpo da notícia" (ex.: caso da Telebras/Grupo Toky) — hoje isso só é pego depois, em
# Python, por titulo_menciona_estatal (que continua ativo como rede de segurança de qualquer
# jeito). Se depois de testar os resultados vierem vazios ou muito menores do que o esperado pra
# estatais que antes traziam notícia normal, mude esta constante pra False — um único ponto de
# reversão, sem precisar mexer em montar_termo.
USAR_INTITLE_NA_BUSCA = True

# mesmo filtro de "fonte própria" do notebook — ver lá a explicação completa do porquê da EBC
FONTES_PROPRIAS_EXCLUIR = {
    "EBC": [
        "agência brasil", "agencia brasil", "ebc", "tv brasil",
        "radioagência nacional", "radioagencia nacional",
        "rádio nacional", "radio nacional", "rádio mec", "radio mec",
    ],
}

# --- Ruído por colisão de sigla/nome com termo comum não relacionado ---
#
# Duas formas diferentes de ruído pedem duas estratégias diferentes:
#
# 1) CONTEXTO_OBRIGATORIO_POR_SIGLA: a sigla colide com uma SIGLA DE OUTRA COISA, usada o
#    tempo todo na imprensa num sentido totalmente diferente. "CDC" é a Companhia Docas do
#    Ceará no nosso CRM, mas na imprensa "CDC" é quase sempre Código de Defesa do Consumidor
#    (ações de consumidor, Procon, etc.) — sem relação nenhuma com a estatal. Aqui a estatal
#    raramente é citada só pela sigla sem nenhuma palavra de porto/doca por perto, então exigir
#    pelo menos uma palavra de contexto no título é uma forma confiável de cortar o ruído sem
#    perder muita notícia real.
CONTEXTO_OBRIGATORIO_POR_SIGLA = {
    "CDC": ["doca", "docas", "porto", "ceara", "terminal portuario", "companhia docas"],
}

# 2) TERMOS_EXCLUIR_POR_SIGLA: a sigla/nome É a forma certa de citar a estatal (não é uma
#    sigla emprestada de outra coisa), mas a MESMA PALAVRA também existe como palavra comum da
#    língua. "Correios" é o nome usual da estatal, mas também aparece em "correio eletrônico"
#    (e-mail), em correios de outros países, etc. Aqui NÃO dá pra exigir uma palavra de
#    contexto (uma notícia real de concurso público ou troca de presidência nos Correios não
#    tem por que mencionar "carteiro" ou "selo") — em vez disso, excluímos só os padrões que
#    claramente indicam uso genérico/de outro país, mantendo tudo o mais.
#    Isto é mais frágil que o filtro de CDC — ficou calibrado com os padrões óbvios; se você
#    ver ruído específico passando, me manda o título exato que eu ajusto esta lista.
TERMOS_EXCLUIR_POR_SIGLA = {
    "Correios": [
        "correio eletronico", "e-mail", "correios de portugal", "correios dos eua",
        "royal mail", "usps", "deutsche post", "correos de", "correios argentinos",
    ],
    # A Embrapa é uma empresa de pesquisa agropecuária — boa parte do "ruído" dela não é uma
    # sigla emprestada nem uma palavra comum, é a própria empresa sendo citada como FONTE
    # TÉCNICA num texto de jornalismo de serviço (agropecuário, "como fazer X"), não uma
    # notícia institucional sobre a Embrapa em si. Isto reduz esse padrão, não elimina — é
    # mais difícil que CDC/Correios porque a citação como fonte É o trabalho normal da empresa.
    # Calibrado com 1 exemplo real reportado; manda mais títulos que passarem que eu ajusto.
    "Embrapa": [
        "como escolher", "como plantar", "como cuidar", "como criar", "como cultivar",
        "veja como", "saiba como", "dicas de", "dicas para", "aprenda a", "passo a passo",
    ],
}

# 3) EXCLUSAO_QUERY_POR_SIGLA: os mesmos padrões de ruído de TERMOS_EXCLUIR_POR_SIGLA (e o
#    mesmo contexto obrigatório de CONTEXTO_OBRIGATORIO_POR_SIGLA), mas embutidos DIRETO na
#    busca que vai pro Google — não só aplicados depois, no título já recebido. Isto importa
#    porque o feed RSS do Google não pagina: ele devolve um número limitado de itens, já
#    escolhidos por ele. Um item de ruído que a gente descarta DEPOIS já ocupou uma das vagas
#    limitadas desse retorno — então, pra estatal com pouca cobertura de imprensa, filtrar só
#    depois pode deixar a lista final mais curta do que precisava. Excluir na própria busca
#    (operador "-\"frase exata\"" do Google — ver nota em montar_termo) deixa mais espaço, dentro
#    do mesmo limite, para notícia de verdade.
#    Mantemos os dois filtros (na busca E depois, em eh_ruido_por_colisao/TERMOS_EXCLUIR_POR_SIGLA)
#    de propósito: o filtro local é a rede de segurança caso o operador de exclusão do Google não
#    funcione perfeitamente em algum caso — não foi testado ao vivo nesta sessão (mesmo bloqueio
#    de rede de sempre pro news.google.com).
EXCLUSAO_QUERY_POR_SIGLA = {
    "Correios": ["concurso de cartas", "correio eletronico", "e-mail"],
    "Embrapa": ["como escolher", "veja como", "saiba como", "dicas de", "dicas para"],
}


def _frase_ou_palavra(termo):
    """Entre aspas se for frase (tem espaço); solto se for uma palavra só — só estética, as
    duas formas funcionam na busca do Google."""
    return f'"{termo}"' if " " in termo else termo


def _termo_exclusao(termo):
    """Sempre entre aspas, mesmo pra palavra única — evita qualquer ambiguidade do Google com
    hífen (ex.: "e-mail") ou outro caractere especial dentro do termo excluído."""
    return f'-"{termo}"'


# --- Ruído institucional: release de assessoria de imprensa, não evento de fato ---
#
# Diferente do ruído por colisão (sigla/palavra emprestada) acima: aqui a notícia É mesmo sobre
# a estatal certa, mas é autopromoção/campanha de marketing recorrente (ex.: "Correios lançam a
# 37ª edição da campanha 'Papai Noel dos Correios'") — não tem nada a ver com o que uma
# consultoria de setor público acompanha (gestão, financeiro, governança, pessoal). Isto é
# GLOBAL (não por sigla), porque qualquer estatal pode ter campanha desse tipo (Caixa, Banco do
# Brasil etc. também fazem). Mantido deliberadamente conservador — prefere deixar passar alguma
# coisa a cortar notícia real; se você ver mais exemplos desse padrão, me manda que eu amplio.
RUIDO_INSTITUCIONAL_GERAL = [
    "edicao da campanha",  # pega "a 37ª edição da campanha...", "a 12ª edição da campanha..." etc.,
                            # qualquer que seja o número — é o padrão clássico de release de assessoria
    "papai noel dos correios",
    "campanha de natal",
    "selo comemorativo",
    "selo postal comemorativo",
]


# --- Ruído por falta de menção no título ---
#
# Terceiro tipo de ruído, diferente dos dois de cima: a sigla/nome está certa e não é ambígua —
# o problema é que o Google News indexa o TEXTO INTEIRO do artigo, não só o título. Uma notícia
# sobre outra empresa que apenas CITA a estatal de passagem em algum parágrafo do corpo (ex.:
# "Grupo Toky registra prejuízo..." citando a Telebras como comparação ou contexto) pode aparecer
# na busca mesmo sem a estatal ser o assunto. Isto vale pra qualquer uma das 44 estatais, não só
# uma sigla específica — por isso é um filtro geral, não por sigla.
# Risco conhecido: corta também o raro caso real em que a manchete usa uma variação parcial do
# nome que não é nem a sigla nem o nome completo exato (ex.: "Banco de Desenvolvimento" em vez de
# "BNDES"/nome completo oficial) — prefere isso a deixar passar notícia que não é sobre a estatal.
def titulo_menciona_estatal(estatal, titulo):
    titulo_norm = normalizar(titulo)
    sigla_norm = normalizar(estatal["sigla"])
    if sigla_norm and sigla_norm in titulo_norm:
        return True
    nome = estatal.get("nome_completo")
    if nome and normalizar(nome) in titulo_norm:
        return True
    return False


def eh_ruido_institucional(titulo):
    titulo_norm = normalizar(titulo)
    return any(normalizar(termo) in titulo_norm for termo in RUIDO_INSTITUCIONAL_GERAL)


# --- Ruído por "citada como fonte", versão estrutural (não lista de frase) ---
#
# Pesquisei antes de implementar: isto é a mesma ideia usada em ferramentas de atribuição de
# citação em jornalismo computacional (ver nota no fim do arquivo) — "distância em palavras
# entre o nome da entidade e um verbo-gatilho de autoria" é a feature mais simples usada antes
# de qualquer parser sintático de verdade. Em vez de decorar frases exatas (o que fizemos pro
# caso específico da EPE/biodiesel), aqui a regra é estrutural: "aponta/revela/mostra/segundo/
# estudo da..." a poucas palavras do nome da estatal, em qualquer ordem, é sinal de que ela foi
# CITADA como autora de um estudo/projeção, não que ela é o SUJEITO do fato relatado.
#
# Risco conhecido e por que isto é escopado só a estatais de pesquisa/estudo (não as 44): a
# mesma heurística aplicada a QUALQUER estatal teria falso negativo real — "Estudo aponta que
# Correios terão déficit recorde" tem "aponta" perto de "Correios", mas aí o déficit É dos
# Correios, só citando um estudo externo sobre ELES. A ambiguidade "cito outra coisa" vs. "sou o
# assunto" só é frequente o bastante pra valer o risco nas estatais cujo trabalho-fim é
# literalmente produzir estudo/projeção (EPE, Embrapa). Adicione mais siglas aqui (ex.: "ipea")
# se e quando entrarem na carteira e tiverem o mesmo padrão.
ESTATAIS_DE_PESQUISA_OU_ESTUDO = {"epe", "embrapa"}

# Verbos/expressões de autoria — todos tratados como podendo vir ANTES ou DEPOIS do nome da
# estatal no título, porque manchete em português usa as duas ordens ("EPE aponta X" e "aponta
# EPE" são igualmente comuns — a segunda é inversão sujeito-verbo típica de atribuição no fim da
# frase). Calibrado com 1 exemplo real (EPE/biodiesel); não é uma lista exaustiva de verbos
# dicendi do português, é o conjunto que cobre os casos vistos até agora.
_CUES_CITACAO_COMO_FONTE = [
    "aponta", "revela", "mostra", "diz", "projeta", "estima", "preve", "constata",
    "conclui", "informa", "divulga", "indica", "avalia", "segundo", "conforme",
    "de acordo com", "estudo da", "levantamento da", "relatorio da", "nota tecnica da",
    "projecao da", "pesquisa da", "dados da",
]

_JANELA_PROXIMIDADE = r"(?:\S+\s+){0,3}"  # até 3 palavras de distância, pra cada lado


def titulo_cita_estatal_como_fonte(estatal, titulo):
    if normalizar(estatal["sigla"]) not in ESTATAIS_DE_PESQUISA_OU_ESTUDO:
        return False

    titulo_norm = normalizar(titulo)
    termos_entidade = [t for t in (estatal.get("sigla"), estatal.get("nome_completo")) if t]

    for termo in termos_entidade:
        termo_norm = normalizar(termo)
        if termo_norm not in titulo_norm:
            continue
        for cue in _CUES_CITACAO_COMO_FONTE:
            cue_norm = normalizar(cue)
            # entidade ... cue (cue aparece depois, dentro da janela)
            if re.search(re.escape(termo_norm) + r"\s+" + _JANELA_PROXIMIDADE + re.escape(cue_norm), titulo_norm):
                return True
            # cue ... entidade (cue aparece antes, dentro da janela)
            if re.search(re.escape(cue_norm) + r"\s+" + _JANELA_PROXIMIDADE + re.escape(termo_norm), titulo_norm):
                return True
    return False


def normalizar(texto):
    """minúsculas e sem acento, pra comparar robusto contra 'Ceará'/'ceara' etc."""
    if not texto:
        return ""
    sem_acento = unicodedata.normalize("NFKD", texto).encode("ascii", "ignore").decode("ascii")
    return sem_acento.lower()


def eh_ruido_por_colisao(estatal_sigla, titulo):
    titulo_norm = normalizar(titulo)

    contexto_necessario = CONTEXTO_OBRIGATORIO_POR_SIGLA.get(estatal_sigla)
    if contexto_necessario:
        tem_contexto = any(normalizar(termo) in titulo_norm for termo in contexto_necessario)
        if not tem_contexto:
            return True

    termos_excluir = TERMOS_EXCLUIR_POR_SIGLA.get(estatal_sigla, [])
    if any(normalizar(termo) in titulo_norm for termo in termos_excluir):
        return True

    return False


# --- Priorização: assuntos que importam mais para o acompanhamento das estatais ---
#
# Calculado aqui no servidor (não só no JS da página) pra ficar num lugar só, reaproveitável
# se isso um dia for pro notebook/relatório em lote também. Cada categoria é uma lista de
# termos; um título "bate" com uma categoria se contém qualquer um dos termos dela.
# Cada categoria tem "termos" (qualquer um deles bate) e, opcionalmente, "excluir" (se
# qualquer um destes aparecer no título, a categoria NÃO bate, mesmo que um termo tenha
# casado). "concurso" sozinho é ambíguo — bate tanto em concurso público de vaga de emprego
# quanto em concurso de cartas/cultural/fotografia. Em vez de restringir o termo (o que
# cortaria manchetes reais como "Concurso Ebserh: seleção nacional avança..."), deixamos
# "concurso" bater normalmente e EXCLUÍMOS os tipos de concurso genérico conhecidos.
CATEGORIAS_RELEVANCIA = {
    "concurso público": {
        "termos": [
            "concurso", "edital de concurso", "selecao publica", "processo seletivo",
            "vagas abertas", "inscricoes abertas", "concurso publico",
            "concurso para preenchimento de vagas", "convocacao de aprovados",
            "homologacao do resultado do concurso", "resultado do concurso",
            "gabarito do concurso", "prova do concurso", "cronograma do concurso",
            "banca organizadora do concurso", "concurso unificado", "concurso nacional",
            "edital de abertura de concurso", "concurso para cargos de nivel medio",
            "concurso para cargos de nivel superior", "lista de aprovados",
        ],
        "excluir": [
            "concurso de cartas", "concurso cultural", "concurso de fotografia",
            "concurso de redacao", "concurso de desenho", "concurso de talentos",
            "concurso de poesia", "concurso de contos", "concurso de miss",
            "concurso de beleza", "concurso musical", "concurso de bandas",
            "concurso literario", "concurso de monografias", "concurso de ensaio",
            "concurso de curtas", "concurso de video", "concurso de fotos",
            "concurso de inovacao", "concurso de projetos", "concurso de startups",
            "concurso de robotica", "concurso de desenho animado", "concurso infantil",
        ],
    },
    "déficit / financeiro": {
        "termos": [
            "deficit", "prejuizo", "rombo", "divida", "crise financeira",
            "resultado negativo", "recuperacao judicial", "calote", "inadimplencia",
            "prejuizo liquido", "prejuizo acumulado", "resultado deficitario",
            "balanco deficitario", "contas no vermelho", "rombo financeiro",
            "rombo bilionario", "divida bilionaria", "endividamento", "insolvencia",
            "colapso financeiro", "socorro financeiro", "aporte emergencial",
            "ajuda financeira do governo", "piora fiscal", "capital social negativo",
            "patrimonio liquido negativo",
        ],
        # "déficit" sozinho também é usado em português pra ESCASSEZ/falta de alguma coisa (de
        # litros de combustível, de energia, de água, de vagas, de moradia...), sem nenhuma
        # relação com o financeiro da própria estatal. Isto aparece sobretudo quando a estatal é
        # uma empresa de PESQUISA/ESTUDO (ex.: EPE) citada como autora de uma projeção — ela não
        # está em déficit, ela só calculou o déficit de outra coisa. Mantemos a notícia (ainda
        # pode interessar, só não é "déficit financeiro"), só tiramos a categoria errada.
        # Calibrado com 1 exemplo real (projeção de déficit de biodiesel, EPE); manda mais
        # títulos que passarem que eu ajusto. As três últimas entradas (atenção, cognitivo,
        # democrático) são sentidos de "déficit" completamente fora de finanças — "déficit de
        # atenção" é termo médico (TDAH), nada a ver com a estatal.
        "excluir": [
            "plano decenal", "deficit habitacional", "deficit de vagas", "deficit hidrico",
            "deficit de litros", "deficit de oferta", "deficit comercial", "deficit publico",
            "deficit nutricional", "deficit cognitivo", "deficit de atencao",
            "deficit democratico", "deficit de infraestrutura",
        ],
        # Além da lista de frase acima (que cobre casos sem relação nenhuma com a estatal, tipo
        # "déficit habitacional"), esta categoria também usa a checagem estrutural de "citada
        # como fonte" (titulo_cita_estatal_como_fonte, ver mais abaixo) — cobre o caso em que a
        # estatal É o assunto do "déficit", mas só porque foi citada como autora de um estudo
        # sobre OUTRA coisa (ex.: "aponta EPE" sobre déficit de combustível do país).
        "sensivel_a_citacao_como_fonte": True,
    },
    "mudança de gestão": {
        "termos": [
            "novo presidente", "troca de comando", "demissao", "exoneracao", "nomeacao",
            "novo diretor", "nova diretoria", "mudanca na diretoria", "renuncia",
            "deixa o cargo", "assume a presidencia", "assume o comando", "interventor",
            "novo ceo", "novo diretor-presidente", "nova presidente", "presidente interino",
            "diretor interino", "saida do presidente", "saida do diretor",
            "indicado para presidencia", "indicado para comandar", "assume a diretoria",
            "deixa a presidencia", "pede demissao", "e exonerado", "e demitido", "e nomeado",
            "toma posse", "assume o cargo", "troca na cupula", "reestruturacao da diretoria",
            "sucessor na presidencia",
        ],
    },
    # As quatro categorias abaixo são novas — pensadas a partir do que a FGV Projetos de fato
    # acompanha numa consultoria de setor público (PPP/concessões, diagnóstico institucional,
    # governança), não só o que já existia (concurso, déficit, troca de gestão). Ainda não
    # calibradas contra ruído real (ao contrário das 3 de cima, que já passaram por rodadas de
    # ajuste a partir de exemplo reportado) — se alguma pegar falso positivo, me manda o título
    # exato que eu ajusto, do mesmo jeito que fizemos com "concurso" e a Embrapa.
    # Mais amplo que "licitação / contratação pública" abaixo (que é especificamente sobre a
    # estatal COMPRANDO algo via licitação formal): aqui é qualquer tipo de edital/chamada
    # pública que representa uma OPORTUNIDADE DE NEGÓCIO pra quem presta serviço de consultoria
    # — inclui fases anteriores à licitação formal (manifestação de interesse, chamada pública,
    # consulta pública) e tipos de edital que não são compra direta (credenciamento, seleção de
    # projeto, cooperação técnica, parceria). Pode se sobrepor com "licitação" e "concurso
    # público" na mesma notícia — isso é esperado, cada categoria é independente.
    "editais abertos / oportunidades de negócio": {
        "termos": [
            "edital", "chamada publica", "chamamento publico", "manifestacao de interesse",
            "procedimento de manifestacao de interesse", "edital de credenciamento",
            "edital de selecao", "edital de cooperacao tecnica", "edital de parceria",
            "edital de financiamento", "consulta publica", "edital de chamamento",
            "chamada de projetos", "edital publicado", "prazo para inscricao no edital",
            "edital disponivel", "edital de contratacao de servicos",
            "chamada publica para selecao", "edital de chamamento publico",
            "termo de referencia publicado", "edital de concessao de uso",
        ],
        # "edital" sozinho também aparece em editais judiciais/cartorários, que não são
        # oportunidade de negócio nenhuma pra consultoria — leilão de imóvel penhorado, citação
        # de parte processual, execução fiscal de dívida. Excluídos aqui.
        "excluir": [
            "edital de intimacao", "edital de citacao", "edital de leilao judicial",
            "edital de execucao fiscal", "edital de usucapiao", "edital de penhora",
            "edital de alienacao fiduciaria", "edital de venda judicial",
            "edital de hasta publica",
        ],
    },
    "licitação / contratação pública": {
        "termos": [
            "licitacao", "edital de licitacao", "pregao eletronico", "tomada de precos",
            "concorrencia publica", "processo licitatorio", "dispensa de licitacao",
            "inexigibilidade de licitacao", "abre licitacao", "licitacao fracassada",
            "licitacao deserta", "licitacao suspensa", "licitacao cancelada",
            "resultado da licitacao", "vencedora da licitacao", "vencedor do pregao",
            "homologacao da licitacao", "adjudicacao do objeto", "licitacao internacional",
            "licitacao para obras", "licitacao para servicos de consultoria",
            "valor estimado da licitacao",
        ],
    },
    "PPP / concessão": {
        "termos": [
            "parceria publico-privada", "contrato de concessao", "leilao de concessao",
            "edital de concessao", "relicitacao", "contrato de concessao publica",
            "modelagem de concessao", "estudo de viabilidade de concessao",
            "concessao rodoviaria", "concessao de saneamento", "concessao portuaria",
            "concessao aeroportuaria", "concessao de distribuicao",
            "renovacao de concessao", "prorrogacao de concessao", "nova concessionaria",
            "leilao de ativos", "programa de parcerias de investimentos",
        ],
    },
    "auditoria / fiscalização": {
        "termos": [
            "tribunal de contas", "tomada de contas", "acordao do tcu", "fiscalizacao do tcu",
            "auditoria", "cgu aponta", "irregularidade apontada", "achado de auditoria",
            "auditoria externa", "auditoria independente aponta", "relatorio de auditoria",
            "fiscalizacao da cgu", "tcu determina", "tcu multa", "tcu suspende",
            "apuracao de irregularidades", "investigacao de irregularidades",
            "esquema de fraude", "desvio de recursos", "inquerito aberto",
            "cgu instaura processo", "sindicancia administrativa", "pf investiga",
            "operacao policial investiga",
        ],
        # "auditoria" sozinho é barulhento: toda estatal publica demonstrações financeiras
        # "auditadas" por rotina, todo ano, sem nenhum achado — isso não é o tipo de notícia que
        # interessa pra esta categoria (que é sobre fiscalização/irregularidade, não sobre o
        # trâmite contábil padrão). Excluímos o texto-padrão que aparece em balanço de rotina.
        "excluir": [
            "demonstracoes financeiras auditadas", "parecer dos auditores independentes",
            "auditoria das demonstracoes financeiras", "auditoria contabil anual",
        ],
    },
    "privatização / reestruturação": {
        "termos": [
            "privatizacao", "privatizar", "venda da estatal", "venda de participacao",
            "oferta publica de acoes", "fusao e incorporacao", "incorporacao societaria",
            "reestruturacao societaria", "processo de privatizacao", "leilao de privatizacao",
            "cisao societaria", "incorporacao pela", "aquisicao da estatal",
            "venda de ativos", "desinvestimento", "abertura de capital", "ipo da estatal",
            "oferta secundaria de acoes", "mudanca de controle acionario",
            "transferencia de controle acionario", "desestatizacao",
        ],
    },
    "greve / paralisação": {
        "termos": [
            "greve", "greve geral", "paralisacao", "param as atividades", "parou as atividades",
            "paralisam atividades", "ameaca de greve", "greve de funcionarios",
            "greve dos trabalhadores", "categoria entra em greve", "sindicato decreta greve",
            "assembleia decide greve", "negociacao salarial fracassada",
            "greve por tempo indeterminado", "manifestacao de funcionarios",
            "paralisacao nacional", "adesao a greve", "servicos afetados pela greve",
        ],
        # "paralisação" sozinho é ambíguo do mesmo jeito que "concurso": também significa obra ou
        # projeto parado por falta de recurso/contrato, nada a ver com greve de funcionário.
        # Excluímos esse outro sentido, mantendo "paralisação" livre pra pegar greve de verdade
        # (ex.: "trabalhadores em greve paralisam atividades da empresa").
        "excluir": [
            "obras paralisadas", "obra paralisada", "paralisacao das obras",
            "paralisacao da obra", "obra parada", "canteiro de obras paralisado",
            "paralisacao do contrato", "projeto paralisado",
        ],
    },
    # Distinta de "mudança de gestão" (que é sobre TROCA DE PESSOA — presidente, diretor): esta
    # é sobre mudança de PRÁTICA/CULTURA institucional — processo mais lento e bem menos
    # "noticiável" que as outras categorias, então espere bem menos cobertura aqui por natureza,
    # não por falha de termo. Tende a aparecer em entrevista de balanço de gestão, anúncio de
    # certificação/selo, ou comunicado institucional — raramente em notícia de rotina.
    "cultura organizacional / governança": {
        "termos": [
            "cultura organizacional", "transformacao cultural", "novo modelo de gestao",
            "programa de integridade", "codigo de conduta", "canal de denuncias",
            "pesquisa de clima organizacional", "clima organizacional",
            "governanca corporativa", "pro-etica", "iso 37001", "selo de integridade",
            "plano de integridade", "metodologias ageis", "profissionalizacao da gestao",
            "diversidade e inclusao", "modernizacao da gestao", "gestao por competencias",
            "plano de cargos e salarios", "avaliacao de desempenho", "meritocracia",
            "great place to work", "iso 9001", "compliance corporativo", "ouvidoria",
            "comite de etica", "conselho de administracao independente",
            "boas praticas de governanca", "ranking de reputacao corporativa",
            "melhores empresas para trabalhar",
        ],
    },
}


def calcular_relevancia(estatal, titulo):
    titulo_norm = normalizar(titulo)
    categorias_encontradas = []
    citada_como_fonte = None  # calculado só sob demanda (é um pouco mais caro que substring)
    for categoria, config in CATEGORIAS_RELEVANCIA.items():
        bateu = any(normalizar(termo) in titulo_norm for termo in config["termos"])
        if bateu and any(normalizar(termo) in titulo_norm for termo in config.get("excluir", [])):
            bateu = False
        if bateu and config.get("sensivel_a_citacao_como_fonte"):
            if citada_como_fonte is None:
                citada_como_fonte = titulo_cita_estatal_como_fonte(estatal, titulo)
            if citada_como_fonte:
                bateu = False
        if bateu:
            categorias_encontradas.append(categoria)
    return categorias_encontradas


def separar_sigla_nome(valor):
    if " — " in valor:
        sigla, nome = valor.split(" — ", 1)
        return sigla.strip(), nome.strip()
    return valor.strip(), None


# Siglas presentes na aba "Organizações" do CRM que NÃO fazem parte da carteira ativa de
# clientes da FGV Projetos (ex.: BNDES) — mantidas fora do radar aqui, em vez de editar a
# planilha de CRM em si, que pode ter outros usos. Lista pequena e explícita de propósito: fácil
# de auditar e de reverter. Comparação sem acento/maiúscula (normalizar), pra não depender de
# digitação exata na planilha.
SIGLAS_FORA_DA_CARTEIRA = {"bndes"}

# Mesma ideia da lista acima, mas ao contrário: estatais que queremos acompanhar e ainda NÃO
# estão na planilha de CRM (ou podem já estar, daqui a pouco — o código abaixo evita duplicar se
# a sigla já vier do CRM). "id" aqui é só um texto identificador, não vem do CRM de verdade.
ESTATAIS_EXTRAS_MANUAIS = [
    {"id": "manual-imbel", "sigla": "IMBEL", "nome_completo": "Indústria de Material Bélico do Brasil"},
]


def carregar_estatais():
    if not os.path.exists(CAMINHO_CRM):
        raise FileNotFoundError(
            f"Não achei o CRM em: {CAMINHO_CRM}\n"
            f"Coloque o arquivo CRM_FGV.xlsx dentro da pasta 'dados' ao lado deste "
            f"radar_servidor.py, ou defina a variável de ambiente CAMINHO_CRM apontando "
            f"para o arquivo."
        )
    df_orgs = pd.read_excel(CAMINHO_CRM, sheet_name="Organizações", header=3)
    estatais = []
    for _, row in df_orgs.iterrows():
        sigla, nome_completo = separar_sigla_nome(str(row["Organização"]))
        if normalizar(sigla) in SIGLAS_FORA_DA_CARTEIRA:
            continue
        estatais.append({"id": row["ID"], "sigla": sigla, "nome_completo": nome_completo})

    siglas_ja_na_lista = {normalizar(e["sigla"]) for e in estatais}
    for extra in ESTATAIS_EXTRAS_MANUAIS:
        if normalizar(extra["sigla"]) not in siglas_ja_na_lista:
            estatais.append(extra)

    return estatais


def montar_termo(estatal, modo, horas=None):
    sigla = estatal["sigla"]
    nome = estatal["nome_completo"]

    # "intitle:" prefixa CADA termo entre aspas separadamente (intitle:"A" OR intitle:"B"), não
    # o grupo inteiro — os exemplos documentados que achei (AAPL, tesla) são de uma entidade só;
    # repetir o prefixo em cada lado do OR é o jeito mais seguro de generalizar sem supor que
    # "intitle:(A OR B)" funcione (não encontrei confirmação disso).
    prefixo = "intitle:" if USAR_INTITLE_NA_BUSCA else ""

    if modo == "sigla" or not nome:
        termo_base = f'{prefixo}"{sigla}"'
    elif modo == "nome_completo":
        termo_base = f'{prefixo}"{nome}"'
    else:
        termo_base = f'{prefixo}"{sigla}" OR {prefixo}"{nome}"'

    # Sempre entre parênteses: tudo que vier depois (contexto obrigatório, exclusão, when:) é
    # um E lógico com o GRUPO INTEIRO — não só com o último termo antes do "OR". Sem isto,
    # '"CDC" OR "Companhia Docas do Ceará" -"x"' seria lido pelo Google como
    # '"CDC" OR ("Companhia Docas do Ceará" E NÃO "x")', não como
    # '("CDC" OR "Companhia Docas do Ceará") E NÃO "x"' — que é o que queremos.
    termo = f"({termo_base})"

    # Contexto obrigatório (ver CONTEXTO_OBRIGATORIO_POR_SIGLA) embutido na própria busca: em
    # vez de só exigir depois, no título já recebido, que uma palavra de porto/doca apareça
    # (o que já fazíamos em eh_ruido_por_colisao), pedimos isso ao próprio Google via grupo
    # "(doca OR docas OR porto OR ...)" — reduz o ruído de CDC/Código de Defesa do Consumidor
    # antes mesmo do item ocupar uma das vagas limitadas que o feed devolve.
    contexto = CONTEXTO_OBRIGATORIO_POR_SIGLA.get(sigla)
    if contexto:
        grupo_contexto = " OR ".join(_frase_ou_palavra(t) for t in contexto)
        termo += f" ({grupo_contexto})"

    # Exclusões conhecidas (ver EXCLUSAO_QUERY_POR_SIGLA) embutidas direto na busca — mesma
    # lógica do contexto acima, só que para fora (excluir) em vez de para dentro (exigir).
    for frase in EXCLUSAO_QUERY_POR_SIGLA.get(sigla, []):
        termo += f" {_termo_exclusao(frase)}"

    if horas:
        # "when:" é um operador de busca do Google (when:1h, when:7d, when:1y...) que limita a
        # busca a um período — documentado, mas não testado ao vivo nesta sessão (mesmo
        # bloqueio de rede de sempre). A vantagem de usar isto DENTRO da busca, em vez de só
        # filtrar depois os itens que o feed devolveu, é que o feed RSS não pagina: ele devolve
        # um número limitado de itens, já escolhidos pelo Google. Para estatais com pouquíssima
        # cobertura de imprensa (ex.: Amazul), pedir ao próprio Google pra procurar dentro de 1
        # ano manda ele buscar mais fundo, em vez de só filtrar o pouco que sobrou de uma busca
        # "recente" por padrão.
        termo += f" when:{horas}h"
    return termo


def montar_url_busca(termo):
    q = quote(termo)
    return f"https://news.google.com/rss/search?q={q}&hl=pt-BR&gl=BR&ceid=BR:pt-BR"


def limpar_titulo(titulo_bruto, nome_fonte):
    if nome_fonte and titulo_bruto.endswith(f" - {nome_fonte}"):
        return titulo_bruto[: -(len(nome_fonte) + 3)].strip()
    return titulo_bruto


def eh_fonte_propria(estatal_sigla, fonte):
    termos_excluir = FONTES_PROPRIAS_EXCLUIR.get(estatal_sigla, [])
    if not termos_excluir or not fonte:
        return False
    fonte_norm = fonte.lower()
    return any(termo in fonte_norm for termo in termos_excluir)


def parsear_feed(xml_bytes, estatal):
    root = ET.fromstring(xml_bytes)
    channel = root.find("channel")
    if channel is None:
        return []
    noticias = []
    for item in channel.findall("item"):
        titulo_bruto = item.findtext("title") or ""
        link = item.findtext("link") or ""
        pub_raw = item.findtext("pubDate")
        source_el = item.find("source")
        fonte = source_el.text if source_el is not None else None
        titulo = limpar_titulo(titulo_bruto, fonte)
        try:
            pub_dt = parsedate_to_datetime(pub_raw) if pub_raw else None
        except Exception:
            pub_dt = None
        noticias.append({
            "estatal_id": estatal["id"],
            "estatal_sigla": estatal["sigla"],
            "estatal_nome_completo": estatal["nome_completo"] or estatal["sigla"],
            "titulo": titulo,
            "fonte": fonte,
            "data_publicacao": pub_dt,
            "link_google": link,
        })
    return noticias


# Busca "site:" extra que roda pra TODAS as estatais: edital/concurso/licitação costuma ser
# publicado primeiro no site oficial (gov.br) antes de qualquer veículo de imprensa replicar, e
# o Google News "padrão" nem sempre indexa bem conteúdo institucional — foi o padrão dos dois
# exemplos reais reportados pra Amazul (comunicado da ANSN, portal de nicho do setor naval).
# NÃO testado ao vivo nesta sessão (mesmo bloqueio de rede de sempre) — se depois de rodar isso
# gov.br continuar sem aparecer pra nenhuma estatal, é sinal de que o domínio não está no índice
# do Google News (aí a solução vira ler o site diretamente, não mais ajuste de query).
#
# "agenciabrasil.ebc.com.br" entra pelo mesmo motivo: a Agência Brasil é a agência de notícias
# pública federal (reporta sobre qualquer estatal, não só a EBC) e o domínio NÃO termina em
# "gov.br" (é ".ebc.com.br"), então o site:gov.br de cima não pega. Reportado como "não aparece
# no filtro" pelo usuário em 2026-11-25. Observação: quando a busca é sobre a PRÓPRIA EBC, itens
# vindos desse domínio continuam sendo removidos — não por esta lista, mas por
# FONTES_PROPRIAS_EXCLUIR["EBC"], que já existia antes e trata a Agência Brasil como fonte
# própria (autopromoção) só nesse caso específico. Pra qualquer outra estatal, os itens entram
# normalmente.
#
# "datacenterdynamics.com.br" entra global (não por sigla) por pedido explícito do usuário:
# data center é um assunto de interesse da consultoria em qualquer estatal, não só numa
# específica (ao contrário do teletime.com.br abaixo, que é trade de telecom e só faz sentido
# pra Telebras). Trade-off: mais uma chamada HTTP em paralelo por estatal a cada busca (tempo
# total sobe um pouco, já que a arquitetura achata tudo numa fila só — ver rodar_radar) em troca
# de cobertura de notícia de data center pra qualquer uma das 44 estatais, não só uma.
FONTES_EXTRAS_GLOBAIS = ["gov.br", "agenciabrasil.ebc.com.br", "datacenterdynamics.com.br"]

# Além da busca global de cima, domínios de nicho específicos de UMA estatal — portal
# especializado do setor dela que raramente aparece sem um filtro explícito. "gov.br" não
# precisa repetir aqui: já está em FONTES_EXTRAS_GLOBAIS pra todo mundo.
#
# "teletime.com.br" é imprensa especializada em telecom — mesmo padrão do navalportoestaleiro.com
# da Amazul (setor naval), achado em 2026-11-25 ao pesquisar onde esse tipo de notícia
# ("fulano abre licitação de R$ X milhões") costuma sair: imprensa trade do setor da estatal,
# não um site de notícia de licitação em geral (não existe um único). Aplicado à Telebras por
# ser a estatal de telecom já confirmada na carteira (caso Grupo Toky, ver comentário acima).
FONTES_EXTRAS_POR_SIGLA = {
    "Amazul": ["navalportoestaleiro.com"],
    "Telebras": ["teletime.com.br"],
}


def _buscar_uma_query(termo, estatal, timeout):
    """Faz UMA chamada ao Google News RSS e devolve (noticias, erro) só pra esse termo."""
    url = montar_url_busca(termo)
    try:
        resp = requests.get(url, timeout=timeout, headers={"User-Agent": "Mozilla/5.0"})
        resp.raise_for_status()
        return parsear_feed(resp.content, estatal), None
    except Exception as e:
        return [], str(e)


def _tarefas_de_busca(estatal, modo, horas):
    """Lista de (termo, é_a_busca_principal) pra uma estatal: a busca normal + as extras
    site-restritas (globais + específicas da sigla, sem repetir domínio)."""
    termo_principal = montar_termo(estatal, modo, horas=horas)
    tarefas = [(termo_principal, True)]
    dominios_extras = list(dict.fromkeys(
        FONTES_EXTRAS_GLOBAIS + FONTES_EXTRAS_POR_SIGLA.get(estatal["sigla"], [])
    ))
    for dominio in dominios_extras:
        tarefas.append((f"{termo_principal} site:{dominio}", False))
    return tarefas


def rodar_radar(lista_estatais, horas, modo):
    todas_noticias = []
    erros = []
    limite = datetime.now(timezone.utc) - timedelta(hours=horas)

    # Agora que toda estatal tem pelo menos 2 buscas (normal + site:gov.br), rodar as buscas de
    # uma estatal em série dentro da mesma tarefa dobraria o tempo total — o oposto do que a
    # paralelização já tinha resolvido. Em vez disso, achatamos TODAS as chamadas HTTP de TODAS
    # as estatais numa fila única, e é essa fila inteira que disputa o pool de
    # MAX_BUSCAS_PARALELAS threads — o tempo total cresce com o número de chamadas, mas
    # continua paralelizado de verdade, não em série por estatal.
    tarefas_achatadas = [
        (estatal, termo, eh_principal)
        for estatal in lista_estatais
        for termo, eh_principal in _tarefas_de_busca(estatal, modo, horas)
    ]

    bruto_por_estatal = {e["id"]: {"noticias": [], "erro_principal": None} for e in lista_estatais}

    with concurrent.futures.ThreadPoolExecutor(max_workers=MAX_BUSCAS_PARALELAS) as executor:
        futuro_para_contexto = {
            executor.submit(_buscar_uma_query, termo, estatal, 15): (estatal, eh_principal)
            for estatal, termo, eh_principal in tarefas_achatadas
        }
        for futuro in concurrent.futures.as_completed(futuro_para_contexto):
            estatal, eh_principal = futuro_para_contexto[futuro]
            noticias, erro = futuro.result()
            registro = bruto_por_estatal[estatal["id"]]
            if erro:
                # só a busca PRINCIPAL falhando é erro de verdade (ex.: sem rede) pra essa
                # estatal — uma busca extra (site:) falhando não derruba a estatal inteira, só
                # não soma aquela fonte a mais nesta rodada.
                if eh_principal:
                    registro["erro_principal"] = erro
            else:
                registro["noticias"].extend(noticias)

    for estatal in lista_estatais:
        registro = bruto_por_estatal[estatal["id"]]
        if registro["erro_principal"]:
            erros.append({"estatal_id": estatal["id"], "sigla": estatal["sigla"], "erro": registro["erro_principal"]})
            continue

        noticias = registro["noticias"]
        noticias = [n for n in noticias if titulo_menciona_estatal(estatal, n["titulo"])]
        noticias = [n for n in noticias if not eh_fonte_propria(estatal["sigla"], n["fonte"])]
        noticias = [n for n in noticias if not eh_ruido_por_colisao(estatal["sigla"], n["titulo"])]
        noticias = [n for n in noticias if not eh_ruido_institucional(n["titulo"])]
        for n in noticias:
            n["relevancia"] = calcular_relevancia(estatal, n["titulo"])

        # filtra pela janela aqui mesmo, item a item
        for n in noticias:
            if n["data_publicacao"] is None or n["data_publicacao"] >= limite:
                todas_noticias.append(n)

    # desduplica por link
    vistos = set()
    unicas = []
    for n in sorted(todas_noticias, key=lambda n: n["data_publicacao"] or datetime.min.replace(tzinfo=timezone.utc), reverse=True):
        if n["link_google"] in vistos:
            continue
        vistos.add(n["link_google"])
        unicas.append(n)

    return unicas, erros


app = FastAPI()

# --- Tela de login (gate simples, pensado pro deploy no Vercel) ------------------------------
#
# Protege o app com UMA senha compartilhada pra todo mundo — não é login por pessoa (não tem
# cadastro, não sabe quem entrou, não dá pra revogar o acesso de uma pessoa só). É só uma
# barreira pra a URL não ficar 100% aberta pra qualquer um que ache o link.
#
# Só liga se a variável de ambiente RADAR_SENHA estiver definida. Rodando localmente (uvicorn,
# sem essa variável setada) o gate fica DESLIGADO sozinho — continua funcionando exatamente como
# antes, sem precisar mexer em nada pra testar na sua máquina. No Vercel, você define RADAR_SENHA
# (e idealmente RADAR_SECRET, usado só pra assinar o cookie de sessão) nas variáveis de ambiente
# do projeto — sem isso, qualquer um com o link entra direto, sem senha nenhuma.
RADAR_SENHA = os.environ.get("RADAR_SENHA")
RADAR_SECRET = os.environ.get("RADAR_SECRET", "troque-este-segredo-via-variavel-de-ambiente-RADAR_SECRET")
NOME_COOKIE_SESSAO = "radar_auth"
VALIDADE_SESSAO_SEGUNDOS = 60 * 60 * 24 * 30  # 30 dias


def _assinar_sessao(payload: str) -> str:
    assinatura = hmac.new(RADAR_SECRET.encode(), payload.encode(), hashlib.sha256).hexdigest()
    return f"{payload}.{assinatura}"


def _sessao_valida(token: str) -> bool:
    """Confere a assinatura do cookie (prova que fomos nós que emitimos, não é só o usuário
    inventando um cookie) e se ainda não passou da validade."""
    try:
        payload, assinatura = token.rsplit(".", 1)
        esperada = hmac.new(RADAR_SECRET.encode(), payload.encode(), hashlib.sha256).hexdigest()
        if not hmac.compare_digest(assinatura, esperada):
            return False
        _, expira_em = payload.split(":")
        return time.time() < int(expira_em)
    except Exception:
        return False


PAGINA_LOGIN = """<!DOCTYPE html>
<html lang="pt-BR"><head><meta charset="UTF-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Radar das Estatais — login</title>
<style>
  body {{ font-family: -apple-system, Segoe UI, Arial, sans-serif; background: #fafafa; display: flex;
         align-items: center; justify-content: center; height: 100vh; margin: 0; }}
  form {{ background: #fff; border: 1px solid #e2e2e2; border-radius: 8px; padding: 32px;
          width: 280px; text-align: center; }}
  h1 {{ font-size: 1.1rem; color: #1C2B45; margin: 0 0 16px 0; }}
  input {{ width: 100%; padding: 10px; border: 1px solid #ccc; border-radius: 5px; margin-bottom: 12px;
           box-sizing: border-box; font-size: 1rem; }}
  button {{ width: 100%; padding: 10px; background: #1C2B45; color: #fff; border: none; border-radius: 5px;
            cursor: pointer; font-size: 0.95rem; }}
  .erro {{ color: #a33; font-size: 0.85rem; margin-bottom: 12px; }}
</style></head>
<body>
  <form method="post" action="/login">
    <h1>Radar das Estatais</h1>
    {erro}
    <input type="password" name="senha" placeholder="Senha de acesso" autofocus required>
    <button type="submit">Entrar</button>
  </form>
</body></html>"""


@app.get("/login", include_in_schema=False)
def pagina_login():
    return HTMLResponse(PAGINA_LOGIN.format(erro=""))


@app.post("/login", include_in_schema=False)
async def fazer_login(request: Request):
    form = await request.form()
    senha_digitada = form.get("senha", "")
    if not RADAR_SENHA or not hmac.compare_digest(senha_digitada, RADAR_SENHA):
        return HTMLResponse(
            PAGINA_LOGIN.format(erro='<div class="erro">Senha incorreta.</div>'),
            status_code=401,
        )
    expira_em = int(time.time()) + VALIDADE_SESSAO_SEGUNDOS
    token = _assinar_sessao(f"ok:{expira_em}")
    resposta = RedirectResponse("/", status_code=303)
    resposta.set_cookie(
        NOME_COOKIE_SESSAO, token, max_age=VALIDADE_SESSAO_SEGUNDOS, httponly=True, samesite="lax",
    )
    return resposta


@app.middleware("http")
async def exigir_login(request: Request, call_next):
    # RADAR_SENHA não definida (uso local, sem Vercel) → gate desligado, comportamento de sempre.
    if not RADAR_SENHA:
        return await call_next(request)
    if request.url.path.startswith("/login"):
        return await call_next(request)
    if _sessao_valida(request.cookies.get(NOME_COOKIE_SESSAO, "")):
        return await call_next(request)
    # Sem sessão válida: nega chamada de API (o front-end já não deveria ter chegado nela sem
    # estar logado) ou manda a navegação normal pra tela de login.
    if request.url.path.startswith("/api/"):
        return JSONResponse({"erro": "não autenticado"}, status_code=401)
    return RedirectResponse("/login", status_code=303)


ESTATAIS_CACHE = None


def get_estatais():
    global ESTATAIS_CACHE
    if ESTATAIS_CACHE is None:
        ESTATAIS_CACHE = carregar_estatais()
    return ESTATAIS_CACHE


@app.get("/api/estatais")
def api_estatais():
    return JSONResponse([{"id": e["id"], "sigla": e["sigla"], "nome_completo": e["nome_completo"]} for e in get_estatais()])


@app.get("/api/buscar")
def api_buscar(
    horas: int = Query(24, ge=1, le=24 * 366, description="janela de tempo em horas (até ~1 ano)"),
    modo: str = Query("ambos", description="sigla | nome_completo | ambos"),
    siglas: str = Query("", description="lista de siglas separadas por vírgula; vazio = todas"),
):
    # validação manual (em vez de Query(pattern=...)/Query(regex=...), que mudou de nome entre
    # versões do FastAPI/Pydantic — isto funciona em qualquer versão)
    if modo not in ("sigla", "nome_completo", "ambos"):
        return JSONResponse(
            {"erro": f"modo inválido: {modo!r}. Use sigla, nome_completo ou ambos."},
            status_code=400,
        )

    estatais = get_estatais()
    if siglas.strip():
        filtro = {s.strip().lower() for s in siglas.split(",")}
        estatais = [e for e in estatais if e["sigla"].lower() in filtro]

    noticias, erros = rodar_radar(estatais, horas=horas, modo=modo)

    noticias_json = [
        {
            "estatal_sigla": n["estatal_sigla"],
            "estatal_nome_completo": n.get("estatal_nome_completo", n["estatal_sigla"]),
            "titulo": n["titulo"],
            "fonte": n["fonte"],
            "data_publicacao": n["data_publicacao"].isoformat() if n["data_publicacao"] else None,
            "link_google": n["link_google"],
            "relevancia": n.get("relevancia", []),
        }
        for n in noticias
    ]

    return JSONResponse({
        "gerado_em": datetime.now(timezone.utc).isoformat(),
        "janela_horas": horas,
        "modo_busca": modo,
        "total_noticias": len(noticias_json),
        "total_erros": len(erros),
        "noticias": noticias_json,
        "erros": erros,
    })


app.mount("/", StaticFiles(directory=os.path.join(os.path.dirname(__file__), "static"), html=True), name="static")
