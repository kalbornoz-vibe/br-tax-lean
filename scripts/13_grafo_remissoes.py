import json
import re
from collections import Counter, defaultdict
from pathlib import Path

from planalto_parser import ANEXOS, STATUTES, load_nodes

# Grafo de remissões explícitas entre normas (foco: ICMS/ISS x regras de transição).
# Só captura remissões com a norma nomeada na mesma frase; só regex, sem inferência.

nodes = load_nodes()
vig = json.loads(Path("data/ast_json/vigencia.json").read_text(encoding="utf-8"))
OUT = Path("data/ast_json/remissoes.json")
DOC = Path("docs/matriz_icms_iss_transicao.md")

# ---------- índice de nós ----------
idx = defaultdict(list)
for n in nodes:
    idx[n["id"]].append(n)
by_id_first = {}


def melhor(id_):
    """Prefere nó ativo; senão qualquer um."""
    lst = idx.get(id_)
    if not lst:
        return None
    for n in lst:
        if n["status"] == "active":
            return n
    return lst[0]


vig_idx = {}
for v in vig:
    vig_idx.setdefault(v["id"], v)

# ---------- normalização ----------
def normalizar(t):
    t = t.replace("\xa0", " ")
    t = re.sub(r"(?<=\d)\s*[ºo°](?![A-Za-zÀ-ÿ])", "º", t)  # "8 o" -> "8º"
    t = re.sub(r"º\s*-\s*(?=[A-Z])", "º-", t)  # "8º -A" -> "8º-A"
    t = re.sub(r"(?<=\d)\s+-\s*(?=[A-Z]\b)", "-", t)
    t = re.sub(r"\bn\s*\.?\s*[ºo°]\s*(?=\d)", "nº ", t)  # "n o 87" -> "nº 87"
    return t


# ---------- padrões ----------
NUM = r"\d+(?:\.\d{3})*º?(?:-[A-Z]{1,2})?"
ROM = r"(?-i:[IVXLC]+(?:-[A-Z])?)"
SEP = r"(?:\s*,\s*e\s+|\s*,\s*|\s+e\s+|\s+ou\s+|\s+a\s+|\s+ao\s+)"
ART = rf"(?P<art>art(?:igos?|s?\.)\s*{NUM}(?:{SEP}{NUM})*)"
PAR = rf"(?P<par>(?:§§?\s*{NUM}(?:{SEP}{NUM})*)|(?:par[áa]grafos?\s+[úu]nico))"
INC = rf"(?P<inc>(?:incisos?|itens?)\s+{ROM}(?:{SEP}{ROM})*)"
ALI = (r"(?P<ali>al[íi]neas?\s+[\"“”']?(?-i:[a-z])(?![A-Za-zÀ-ÿ])[\"“”']?(?:" + SEP
       + r"[\"“”']?(?-i:[a-z])(?![A-Za-zÀ-ÿ])[\"“”']?)*)")
CAPUT = r"(?P<cap>caput)"
COMP = rf"(?:{ART}|{PAR}|{INC}|{ALI}|{CAPUT})"
COMP_U = re.sub(r"\?P<\w+>", "?:", COMP)  # sem nomes (repetido na cadeia)
GLUE = r"(?:\s*,\s*(?:d[oae]s?\s+|e\s+)?|\s+d[oae]s?\s+|\s+e\s+|\s+)"

STAT_NORM = (
    r"(?P<lc>Lei\s+Complementar\s+(?:Federal\s+)?(?:nº\s*)?(?P<lcn>\d{1,3}(?:\.\d{3})*))"
    r"|(?P<ec>Emenda\s+Constitucional\s+(?:nº\s*)?(?P<ecn>\d{1,3}))"
    r"|(?P<dl>Decreto-Lei\s+(?:nº\s*)?(?P<dln>\d{1,3}(?:\.\d{3})*))"
    r"|(?P<dec>Decreto\s+(?:nº\s*)?(?P<decn>\d{1,3}(?:\.\d{3})*))"
    r"|(?P<mp>Medida\s+Provisória\s+(?:nº\s*)?(?P<mpn>\d{1,3}(?:\.\d{3})*(?:-\d+)?))"
    r"|(?P<lei>Lei\s+(?:Federal\s+)?(?:nº\s*)?(?P<lein>\d{1,2}\.\d{3}))"
    r"|(?P<cf>Constitui[çc][ãa]o(?!\s+(?:Estadual|do\s+Estado|Distrital))(?:\s+Federal|\s+da\s+Rep[úu]blica(?:\s+Federativa\s+do\s+Brasil)?)?(?!\s+de\s+19\d\d))"
    r"|(?P<adct>Ato\s+das\s+Disposi[çc][õo]es\s+Constitucionais\s+Transit[óo]rias|ADCT)"
    r"|(?P<ctn>C[óo]digo\s+Tribut[áa]rio\s+Nacional|CTN)"
    r"|(?P<cod>C[óo]digo\s+(?:Civil|Penal|de\s+Processo\s+Civil|de\s+Defesa\s+do\s+Consumidor|Comercial))"
)
# demonstrativos exigem prefixo d/n (evita "Art. 1º Esta Lei")
STAT_DEM = (
    r"(?P<dem>(?:desta|deste|nesta|neste|da\s+presente|do\s+presente)\s+"
    r"(?P<demn>Lei\s+Complementar|Lei|Decreto-Lei|Decreto|Constitui[çc][ãa]o|Emenda\s+Constitucional|"
    r"Ato\s+das\s+Disposi[çc][õo]es\s+Constitucionais\s+Transit[óo]rias|ADCT|C[óo]digo))"
)
GLUE_L = r"\s*,?\s*(?:d[oae]s?|n[oa]s?|pel[oa]s?)\s+"
CHAIN_RE = re.compile(
    rf"(?P<chain>{COMP_U}(?:{GLUE}{COMP_U})*)(?:{GLUE_L}(?:{STAT_NORM})|\s+{STAT_DEM})",
    re.I,
)
COMP_RE = re.compile(COMP, re.I)
PLURAL_RE = re.compile(r"\b(?:arts?\.|§)[^;]{0,60}\bd[ao]s\s+Leis\b", re.I)
ANOT_RE = re.compile(
    r"^\(?\s*(?:Reda[çc][ãa]o|Inclu[ií]d|Revogad|Vide|Acrescid|Vig[êe]ncia|Produ[çc][ãa]o|Regulament|Renumerad|"
    r"Vetad|Declarad|Texto|Parte|Mantid|Alterad|Suprimid|Vig)",
    re.I,
)

# Número da norma -> código do registro, para todas as normas do corpus.
ALIAS = {"LC214": "LCP214", "LEI5172": "CTN", "DEC3048": "RPS", "DEC9580": "RIR"}  # decreto citado = regulamento anexo


def codigo(tipo, numero):
    c = tipo + numero.replace(".", "")
    c = ALIAS.get(c, c)
    return c if c in STATUTES or c in ANEXOS.values() else None


DEM_MAP = {
    "lei complementar": None, "lei": None, "decreto-lei": None, "decreto": None, "constituição": "CF88",
    "constituicao": "CF88", "emenda constitucional": None, "ato das disposições constitucionais transitórias": "ADCT",
    "adct": "ADCT", "código": None,
}


def classificar(m, ctx):
    """Devolve (codigo_ou_None, nome). ctx = código da norma a que 'desta Lei' se refere."""
    g = m.groupdict()
    if g.get("dem"):
        nome = re.sub(r"\s+", " ", g["demn"]).lower()
        if nome in ("lei complementar", "lei", "decreto-lei", "decreto", "emenda constitucional", "código"):
            # só vale se o contexto for do mesmo gênero de norma
            return ctx, ctx
        return DEM_MAP.get(nome), DEM_MAP.get(nome)
    if g.get("lc"):
        n = g["lcn"].replace(".", "")
        return codigo("LC", n), f"LC {n}"
    if g.get("ec"):
        return codigo("EC", g["ecn"]), f"EC {g['ecn']}"
    if g.get("dl"):
        n = g["dln"].replace(".", "")
        return codigo("DEL", n), f"Decreto-Lei {g['dln']}"
    if g.get("dec"):
        return codigo("DEC", g["decn"]), f"Decreto {g['decn']}"
    if g.get("mp"):
        return codigo("MP", g["mpn"]), f"MP {g['mpn']}"
    if g.get("lei"):
        return codigo("LEI", g["lein"]), f"Lei {g['lein']}"
    if g.get("cf"):
        return "CF88", "CF88"
    if g.get("adct"):
        return "ADCT", "ADCT"
    if g.get("ctn"):
        return "CTN", "CTN"
    if g.get("cod"):
        return None, re.sub(r"\s+", " ", g["cod"])
    return None, "?"


# ---------- contexto de citação ("desta Lei" dentro de bloco :qN.) ----------
STAT_ANY = re.compile(STAT_NORM, re.I)
CODE_TO_CTX = {}


def contexto_do_no(n):
    """Código da norma a que 'desta Lei' se refere: a própria, ou a emendada se o nó é citação."""
    m = re.match(r"^([A-Z0-9-]+):(art\.[^:]+):q", n["id"])
    if not m:
        return n["statute"]
    cab = melhor(f"{m.group(1)}:{m.group(2)}")
    if cab is None:
        return n["statute"]
    t = normalizar(cab["text"])
    s = STAT_ANY.search(t)
    if s:
        cod, _ = classificar(s, None)
        return cod or "FORA"  # emenda a lei fora do corpus: "desta Lei" não é resolvível
    return "CF88" if n["statute"] == "EC132" else n["statute"]  # citação aninhada (ex.: art. 156-B da CF)


def num_id(s):
    s = s.strip().rstrip(".")
    s = s.replace("º", "").replace(".", "")
    return s.upper()


def romano_val(r):
    vals = {"I": 1, "V": 5, "X": 10, "L": 50, "C": 100}
    tot = 0
    base = r.split("-")[0]
    for i, c in enumerate(base):
        v = vals[c]
        tot += -v if i + 1 < len(base) and vals[base[i + 1]] > v else v
    return tot


def int_para_romano(n):
    out = ""
    for v, s in [(100, "C"), (90, "XC"), (50, "L"), (40, "XL"), (10, "X"), (9, "IX"), (5, "V"), (4, "IV"), (1, "I")]:
        while n >= v:
            out += s
            n -= v
    return out


def lista(txt, tipo):
    """Extrai valores de uma lista/intervalo. Intervalos só se numéricos puros; senão pontas."""
    if tipo == "ali":
        corpo = re.sub(r"^al[íi]neas?\s*", "", txt, flags=re.I)
        partes = re.split(r"\s*,\s*e\s+|\s*,\s*|\s+e\s+|\s+ou\s+", corpo)
        return [re.sub(r"[\"“”']", "", p).strip() for p in partes if p.strip()]
    if tipo == "inc":
        corpo = re.sub(r"^(?:incisos?|itens?)\s+", "", txt, flags=re.I)
        tok = re.findall(r"[IVXLC]+(?:-[A-Z])?|\sa\s|\sao\s", " " + corpo + " ")
    else:
        corpo = re.sub(r"^(?:art(?:igos?|s?\.)|§§?)\s*", "", txt, flags=re.I)
        tok = re.findall(NUM + r"|\sa\s|\sao\s", " " + corpo + " ")
    tok = [t.strip() if t.strip() not in ("a", "ao") else "RANGE" for t in tok]
    res = []
    i = 0
    while i < len(tok):
        if i + 2 < len(tok) + 0 and tok[i + 1] == "RANGE" and i + 2 < len(tok):
            a, b = tok[i], tok[i + 2]
            if tipo == "inc" and "-" not in a + b:
                res += [int_para_romano(k) for k in range(romano_val(a), romano_val(b) + 1)]
            elif tipo != "inc" and re.fullmatch(r"\d+º?", a) and re.fullmatch(r"\d+º?", b):
                res += [str(k) for k in range(int(a.rstrip("º")), int(b.rstrip("º")) + 1)]
            else:
                res += [a, b]
            i += 3
        else:
            if tok[i] != "RANGE":
                res.append(tok[i])
            i += 1
    return res


def interpretar_cadeia(chain):
    """Devolve (arts, pars, incs, alis, ambiguo_motivo)."""
    comps = list(COMP_RE.finditer(chain))
    tipos = []
    for c in comps:
        for k in ("art", "par", "inc", "ali", "cap"):
            if c.group(k):
                tipos.append((k, c.group(k), c.start(), c.end()))
                break
    # ambiguidade: conectivo "e/ou" entre componentes de tipos diferentes
    for (k1, _, _, e1), (k2, _, s2, _) in zip(tipos, tipos[1:]):
        glue = chain[e1:s2].strip().lower()
        if k1 != k2 and re.fullmatch(r",?\s*(e|ou)", glue):
            return None, "conectivo_entre_niveis"
    cont = Counter(k for k, *_ in tipos if k != "cap")
    if any(v > 1 for v in cont.values()) and len(cont) > 1:
        return None, "componentes_repetidos"
    arts, pars, incs, alis = [], [], [], []
    for k, txt, *_ in tipos:
        if k == "art":
            arts += [num_id(x) for x in lista(txt, "art")]
        elif k == "par":
            if re.search(r"[úu]nico", txt, re.I):
                pars.append("unico")
            else:
                pars += [num_id(x) for x in lista(txt, "par")]
        elif k == "inc":
            incs += lista(txt, "inc")
        elif k == "ali":
            alis += lista(txt, "ali")
    if not arts:
        return None, "sem_artigo"
    if len(arts) > 1 and (pars or incs or alis):
        return None, "multiplos_artigos_com_subdispositivo"
    if len(arts) * max(1, len(pars)) * max(1, len(incs)) * max(1, len(alis)) > 60:
        return None, "expansao_grande"
    return (arts, pars, incs, alis), None


def resolver(cod, arts, pars, incs, alis):
    """Gera ids alvo e resolve cada um. Devolve lista de dicts."""
    out = []
    for a in arts:
        for p in pars or [None]:
            for i in incs or [None]:
                for al in alis or [None]:
                    partes = [f"art.{a}"]
                    if p:
                        partes.append(f"par.{p}")
                    if i:
                        partes.append(f"inc.{i}")
                    if al:
                        partes.append(f"al.{al}")
                    disp = ":".join(partes)
                    out.append((disp, partes))
    res = []
    for disp, partes in out:
        alvo = f"{cod}:{disp}"
        n = melhor(alvo)
        if n:
            res.append((disp, alvo, "resolvido", n["status"]))
            continue
        achou = None
        for k in range(len(partes) - 1, 0, -1):
            cand = f"{cod}:{':'.join(partes[:k])}"
            if melhor(cand):
                achou = cand
                break
        if achou:
            res.append((disp, achou, "destino_parcial", melhor(achou)["status"]))
        else:
            res.append((disp, None, "sem_destino", None))
    return res


# ---------- varredura ----------
refs = []
cont_amb = Counter()
cont_anot = 0
vistos = set()
for n in nodes:
    if n["status"] != "active":
        continue
    texto = normalizar(n["text"])
    if n["type"] == "artigo":  # tira "Art. 13" do cabeçalho (evita "Art. 13 - O art. 178" virar cadeia)
        mid = re.search(r"art\.(\d+(?:-[A-Z]+)?)$", n["id"])
        if mid:
            texto = re.sub(rf"^[\s“\"]*Art\.?\s*{re.escape(mid.group(1))}\s*º?\s*[.\-–]?\s*", "", texto,
                           count=1, flags=re.I)
    ctx = None
    for m in CHAIN_RE.finditer(texto):
        ini = m.start()
        # anotações de redação: "(Incluído pelo art. 3º da Lei ...)"
        par = texto.rfind("(", 0, ini)
        if par != -1 and texto.find(")", par, ini) == -1 and ANOT_RE.match(texto[par:par + 30]):
            cont_anot += 1
            continue
        if ctx is None:
            ctx = contexto_do_no(n)
        cod, nome = classificar(m, ctx)
        dem = bool(m.groupdict().get("dem"))
        if dem and (ctx in (None, "FORA") or cod is None):
            cont_amb["demonstrativo_nao_resolvivel"] += 1
            continue
        if dem and cod != ctx:
            cont_amb["demonstrativo_nao_resolvivel"] += 1
            continue
        parsed, motivo = interpretar_cadeia(m.group("chain"))
        if parsed is None:
            cont_amb[motivo] += 1
            continue
        arts, pars, incs, alis = parsed
        trecho = re.sub(r"\s+", " ", texto[max(0, ini - 25):m.end() + 25]).strip()[:120]
        if cod is None:
            disp = ":".join(
                [f"art.{'/'.join(arts)}"] + ([f"par.{'/'.join(pars)}"] if pars else [])
                + ([f"inc.{'/'.join(incs)}"] if incs else [])
            )
            chave = (n["seq"], nome, disp)
            if chave in vistos:
                continue
            vistos.add(chave)
            refs.append({"origem": n["id"], "origem_seq": n["seq"], "alvo_norma": nome, "alvo_id": None,
                         "resolucao": "fora_do_corpus", "trecho": trecho, "dispositivo": disp, "alvo_status": None})
            continue
        for disp, alvo, resol, st in resolver(cod, arts, pars, incs, alis):
            chave = (n["seq"], cod, disp)
            if chave in vistos:
                continue
            vistos.add(chave)
            refs.append({"origem": n["id"], "origem_seq": n["seq"], "alvo_norma": cod, "alvo_id": alvo,
                         "resolucao": resol, "trecho": trecho, "dispositivo": disp, "alvo_status": st})
    if PLURAL_RE.search(texto):
        cont_amb["plural_leis"] += 1

OUT.write_text("[\n" + ",\n".join(json.dumps(r, ensure_ascii=False) for r in refs) + "\n]\n", encoding="utf-8")

# ---------- resumo ----------
c = Counter(r["resolucao"] for r in refs)
print(f"remissões: {len(refs)}")
for k, v in c.most_common():
    print(f"  {k}: {v}")
print("alvo não-ativo:", sum(1 for r in refs if r["alvo_status"] not in (None, "active")))
print("ambíguas puladas:", dict(cont_amb), "| anotações puladas:", cont_anot)
print("por alvo:", dict(Counter(r["alvo_norma"] for r in refs if r["resolucao"] != "fora_do_corpus").most_common(15)))

# ---------- matriz ----------
ICMS_ISS = {"LC87", "LC116", "LC24", "LC160", "LC192", "DEL406"}
CONST = {"CF88", "ADCT", "EC132", "LCP214"}


def art_num(id_):
    m = re.match(r"^[A-Z0-9-]+:art\.(\d+)", id_)
    return int(m.group(1)) if m else None


def origem_transicao(r):
    est = r["origem"].split(":")[0]
    a = art_num(r["origem"])
    if est == "EC132" or est == "DEC12955":
        return True
    if est == "ADCT":
        return a is not None and 124 <= a <= 135
    if est == "LCP214":
        return a is not None and (342 <= a <= 370 or 378 <= a <= 389 or 499 <= a <= 544)
    return False


def vigencia(r):
    cands = []
    if r["alvo_id"]:
        cands.append(r["alvo_id"])
    m = re.match(r"^art\.([^:]+)", r["dispositivo"])
    if m and r["alvo_norma"] in ICMS_ISS | {"LEI9718", "LEI10637", "LEI10833"}:
        cands.append(f"{r['alvo_norma']}:art.{m.group(1)}")
    # do mais específico ao artigo
    for cnd in cands:
        v = vig_idx.get(cnd)
        if v:
            if v["inicio"] or v["fim"]:
                return f"{v['inicio'] or '—'} a {v['fim'] or '—'}"
            return "—"
    return "—"


def cel(s):
    return str(s).replace("|", "\\|").replace("\n", " ")


def art_origem(id_):
    m = re.match(r"^([A-Z0-9-]+:art\.[^:]+)", id_)
    return m.group(1) if m else id_


def art_alvo(r):
    m = re.match(r"^art\.([^:]+)", r["dispositivo"])
    return f"{r['alvo_norma']}:art.{m.group(1)}" if m else r["alvo_norma"]


def tabela(rows, titulo_vazio):
    if not rows:
        return [titulo_vazio, ""]
    L = []
    if len(rows) <= 150:
        L.append("| origem | alvo | resolução | vigência do alvo | trecho |")
        L.append("|---|---|---|---|---|")
        for r in rows:
            alvo = r["alvo_id"] or f"{r['alvo_norma']}:{r['dispositivo']}"
            L.append(f"| {cel(r['origem'])} | {cel(alvo)} | {r['resolucao']} | {vigencia(r)} | {cel(r['trecho'])} |")
    else:
        g = defaultdict(list)
        for r in rows:
            g[(art_origem(r["origem"]), art_alvo(r))].append(r)
        L.append(f"Agrupado por (artigo de origem → artigo alvo): {len(rows)} remissões em {len(g)} pares.")
        L.append("")
        L.append("| origem (art.) | alvo (art.) | n | resoluções | vigência do alvo | trecho (exemplo) |")
        L.append("|---|---|---|---|---|---|")
        for (o, a), lst in sorted(g.items(), key=lambda kv: (kv[0][0], kv[0][1])):
            rc = Counter(x["resolucao"] for x in lst)
            rs = ", ".join(f"{k} {v}" for k, v in rc.items())
            L.append(f"| {cel(o)} | {cel(a)} | {len(lst)} | {rs} | {vigencia(lst[0])} | {cel(lst[0]['trecho'])} |")
    L.append("")
    return L


A = [r for r in refs if origem_transicao(r) and r["alvo_norma"] in ICMS_ISS]
B = [r for r in refs if r["origem"].split(":")[0] in ICMS_ISS and r["alvo_norma"] in CONST]


def hipoteses(r):
    h = []
    est_alvo = r["alvo_norma"]
    em_citacao = ":q" in r["origem"]
    if r["resolucao"] == "sem_destino":
        h.append("extração incompleta do dispositivo alvo?")
        h.append("dispositivo revogado ou retirado da versão consolidada?")
        if em_citacao or origem_transicao(r):
            h.append("remissão a redação futura / dispositivo incluído por outra norma?")
        h.append("numeração/OCR divergente no texto de origem?")
    else:
        h.append("parágrafo, inciso ou alínea não extraído ou inexistente na versão extraída?")
        if r["alvo_status"] not in (None, "active"):
            h.append(f"artigo mais próximo com status {r['alvo_status']}: dispositivo revogado?")
        if em_citacao or origem_transicao(r):
            h.append("remissão a redação futura?")
    if r["origem"].split(":")[0] in ICMS_ISS and est_alvo in ("CF88", "ADCT"):
        h.append("remissão a texto constitucional anterior à CF/88 ou a redação anterior?")
    return "; ".join(h)


def relevante_C(r):
    if r["resolucao"] not in ("sem_destino", "destino_parcial"):
        return False
    est = r["origem"].split(":")[0]
    return (r["alvo_norma"] in ICMS_ISS or est in ICMS_ISS or origem_transicao(r)
            and r["alvo_norma"] in ICMS_ISS | CONST)


C = [r for r in refs if relevante_C(r)]
# prioridade: origem em transição -> ICMS/ISS e vice-versa primeiro
C.sort(key=lambda r: (0 if (origem_transicao(r) and r["alvo_norma"] in ICMS_ISS) else
                      1 if (r["origem"].split(":")[0] in ICMS_ISS and r["alvo_norma"] in CONST) else 2,
                      0 if r["resolucao"] == "sem_destino" else 1, r["origem_seq"]))

L = ["# Matriz de remissões: leis do ICMS/ISS x regras de transição", ""]
L += ["Gerado por `scripts/13_grafo_remissoes.py` a partir de `data/ast_json/nodes/` e `data/ast_json/vigencia.json`.",
      "Texto para revisão por tributarista: as hipóteses da seção C são apenas tecnicas (de extração ou de método) e não afirmam defeito jurídico.", ""]
L += ["## A. Regras de transição que remetem às leis do ICMS/ISS", "",
      "Origens: ADCT arts. 124 a 135, EC 132, LC 214 arts. 342-370, 378-389 e 499-544, Decreto 12.955. "
      "Alvos: LC 87, LC 116, LC 24, LC 160, LC 192 e DL 406. Origens com `:qN.` são texto citado dentro de artigo alterador "
      "(nesses casos 'desta Lei' é lida como a norma alterada).", ""]
L += tabela(A, "Nenhuma remissão encontrada.")
L += ["## B. Leis do ICMS/ISS que remetem à CF, ADCT, EC 132 e LC 214", "",
      "Origens: LC 87, LC 116, LC 24, LC 160, LC 192 e DL 406 (nós ativos).", ""]
L += tabela(B, "Nenhuma remissão encontrada.")
L += ["## C. Remissões sem destino ou com destino parcial", "",
      f"Total: {len(C)} (sem_destino {sum(1 for r in C if r['resolucao']=='sem_destino')}, "
      f"destino_parcial {sum(1 for r in C if r['resolucao']=='destino_parcial')}). "
      "Inclui remissões envolvendo as leis do ICMS/ISS ou as disposições de transição. A coluna 'hipótese' lista apenas possibilidades "
      "técnicas a verificar na fonte; não indica defeito da norma.", "",
      "| origem | alvo citado | resolução | alvo parcial | trecho literal | hipótese |", "|---|---|---|---|---|---|"]
for r in C:
    L.append(f"| {cel(r['origem'])} | {cel(r['alvo_norma'] + ':' + r['dispositivo'])} | {r['resolucao']} | "
             f"{cel(r['alvo_id'] or '—')} | {cel(r['trecho'])} | {hipoteses(r)} |")
L.append("")
cc = Counter(r["resolucao"] for r in refs)
L += ["## D. Estatísticas e limites do método", "",
      f"- Remissões extraídas: {len(refs)} (resolvido {cc['resolvido']}, destino_parcial {cc['destino_parcial']}, "
      f"sem_destino {cc['sem_destino']}, fora_do_corpus {cc['fora_do_corpus']}).",
      f"- Seção A: {len(A)} remissões; seção B: {len(B)}; seção C: {len(C)}.",
      f"- Frases ambíguas ignoradas: {sum(cont_amb.values())} ({', '.join(f'{k} {v}' for k, v in cont_amb.items())}); "
      f"anotações de redação do tipo '(Incluído pelo art. ... da Lei ...)' ignoradas: {cont_anot}.",
      "- Método: expressões regulares sobre o texto dos nós ativos. Só remissões explícitas com a norma nomeada na mesma frase; "
      "remissões sem norma ('art. 5º') não entram.",
      "- 'Desta Lei' dentro de bloco citado é lida como a norma alterada, conforme o cabeçalho do artigo alterador.",
      "- Não se verifica o conteúdo do dispositivo alvo, apenas sua existência no registro; a redação citada pode ser a de outra época.",
      "- Remissões a mais de uma norma com artigos elípticos ('arts. 3º e 4º das Leis ...'), 'item' da lista de serviços e Anexos não são resolvidas.",
      "- Quando há versões duplicadas do mesmo id, prefere-se o nó ativo; o status do alvo vai em `alvo_status` no JSON.", ""]
DOC.write_text("\n".join(L), encoding="utf-8")
print(f"A={len(A)} B={len(B)} C={len(C)} -> {DOC}")
