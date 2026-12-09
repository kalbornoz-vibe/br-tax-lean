import BrTaxChecks.NaoCumulatividade

namespace BrTaxChecks.Transicao

open BrTaxChecks.NaoCumulatividade

/-!
Transição 2026–2033 (LC 214/2025, arts. 342 a 370 e 542 a 544; EC 132/2023, ADCT arts. 125 a 135).

Convenções: valores em centavos, alíquotas em basis points (90 = 0,90%), períodos de apuração
mensais. Os fatos geradores de dezembro do ano Y são confrontados com ajustes (devolução,
cancelamento, bonificação, ajuste de preço) de janeiro de Y+1.

Premissas de modelagem (não literais na lei):
* as alíquotas de referência são fixadas por resolução do Senado (art. 349); os valores de `Params`
  são ilustrativos e só servem para dimensionar as assimetrias;
* a alíquota do IBS em 2029–2032 é tomada como a fração de referência complementar à de ICMS/ISS
  (objetivo do ADCT art. 130, II; a equivalência não é autoexecutável);
* os arts. 499 a 541 da LC 214 (`lcp214_arts_499_541.txt`) foram lidos: só alteram outras leis e não
  contêm regra de ultratividade do PIS/COFINS nem de transição de créditos. Os achados que dependiam
  disso estão confirmados, não mais condicionais.
-/

/-! ### 1. Cronograma ano a ano -/

def anos : List Nat := [2026, 2027, 2028, 2029, 2030, 2031, 2032, 2033]

structure Params where
  cbsRefBps    : Nat := 880   -- alíquota de referência da CBS (ilustrativa)
  ibsRefBps    : Nat := 1770  -- alíquota de referência do IBS, estados + municípios (ilustrativa)
  pisCofinsBps : Nat := 925   -- PIS/COFINS não cumulativo (Leis 10.637 e 10.833)
  icmsIssBps   : Nat := 1770  -- carga ilustrativa de ICMS/ISS
  deriving Repr

/-- Décimos de ICMS/ISS e de seus benefícios remanescentes (ADCT art. 128 e art. 129). -/
def icmsDecimos (ano : Nat) : Nat :=
  if ano ≤ 2028 then 10 else if ano ≤ 2032 then 10 - (ano - 2028) else 0

def cbsVigente (ano : Nat) : Bool := 2026 ≤ ano               -- art. 346; art. 544, VI
def ibsVigente (ano : Nat) : Bool := 2026 ≤ ano               -- art. 343; art. 544, VI
def pisCofinsVigente (ano : Nat) : Bool := ano ≤ 2026         -- art. 542 (2027); ADCT art. 126, II
def icmsIssVigente (ano : Nat) : Bool := ano ≤ 2032           -- art. 543 (2033); ADCT art. 129
def compensaPisCofins (ano : Nat) : Bool := ano == 2026       -- art. 348; ADCT art. 125, § 1º

def cbsBps (p : Params) (ano : Nat) : Nat :=
  if ano < 2026 then 0
  else if ano == 2026 then 90                                  -- art. 346
  else if ano ≤ 2028 then p.cbsRefBps - 10                     -- art. 347; ADCT art. 127, p.ú.
  else p.cbsRefBps

def ibsBps (p : Params) (ano : Nat) : Nat :=
  if ano < 2026 then 0
  else if ano ≤ 2028 then 10                                   -- arts. 343 e 344 (0,1% / 0,05% + 0,05%)
  else p.ibsRefBps * (10 - icmsDecimos ano) / 10

def pisCofinsBps (p : Params) (ano : Nat) : Nat :=
  if pisCofinsVigente ano then p.pisCofinsBps else 0

def icmsIssBps (p : Params) (ano : Nat) : Nat :=
  p.icmsIssBps * icmsDecimos ano / 10

structure Linha where
  ano       : Nat
  cbs       : Nat
  ibs       : Nat
  pisCofins : Nat
  icmsIss   : Nat
  compensa  : Bool
  decimos   : Nat
  marco     : String
  deriving Repr

def marco : Nat → String
  | 2026 => "CBS 0,9% + IBS 0,1% de teste, compensados com PIS/COFINS ou dispensados (arts. 343, 346, 348; ADCT 125)"
  | 2027 => "CBS plena (ref. − 0,1 p.p.), IBS 0,05% + 0,05%; extinção do PIS/COFINS e IPI zerado (arts. 344, 347, 542; ADCT 126, 127)"
  | 2028 => "idem 2027 (arts. 344 e 347 cobrem 2027–2028)"
  | 2029 => "IBS cresce; ICMS/ISS e benefícios a 9/10 (ADCT 128, I; arts. 342, I-II, 501, 508, 544, IV)"
  | 2030 => "ICMS/ISS e benefícios a 8/10 (ADCT 128, II); CBS pode sofrer redutor (art. 368)"
  | 2031 => "ICMS/ISS e benefícios a 7/10 (ADCT 128, III)"
  | 2032 => "ICMS/ISS e benefícios a 6/10 (ADCT 128, IV); saldos credores de ICMS apurados ao final do ano (ADCT 134)"
  | 2033 => "ICMS/ISS extintos; IBS pleno (art. 543; ADCT 129); saldos de ICMS em 240 parcelas (ADCT 134, § 3º)"
  | _    => ""

def cronograma (p : Params) : List Linha :=
  anos.map fun a =>
    { ano := a, cbs := cbsBps p a, ibs := ibsBps p a, pisCofins := pisCofinsBps p a
      icmsIss := icmsIssBps p a, compensa := compensaPisCofins a, decimos := icmsDecimos a
      marco := marco a }

def pct (b : Nat) : String := s!"{b / 100},{(b % 100) / 10}{b % 10}%"

#eval show IO Unit from do
  for l in cronograma {} do
    IO.println s!"{l.ano}: CBS {pct l.cbs} IBS {pct l.ibs} PIS/COFINS {pct l.pisCofins} ICMS/ISS {pct l.icmsIss} ({l.decimos}/10) compensa={l.compensa}"
    IO.println s!"      {l.marco}"

theorem icms_reduz_10_por_ano :
    (anos.filter fun a => 2029 ≤ a && a ≤ 2032).map icmsDecimos = [9, 8, 7, 6] := by decide

theorem pis_cofins_so_ate_2026 : anos.filter pisCofinsVigente = [2026] := by decide

theorem icms_iss_ate_2032 :
    anos.filter icmsIssVigente = [2026, 2027, 2028, 2029, 2030, 2031, 2032] := by decide

theorem sem_lacuna_de_materia :
    anos.all (fun a => (pisCofinsVigente a || cbsVigente a) && (icmsIssVigente a || ibsVigente a))
      = true := by decide

theorem compensacao_so_em_2026 : anos.filter compensaPisCofins = [2026] := by decide

/-- Neutralidade 2027–2028: a redução de 0,1 p.p. da CBS (art. 347) compensa o IBS de 0,1% (art. 344),
inclusive com redução proporcional de alíquota (art. 344, p.ú., I; art. 347, § 1º, I) e com os
combustíveis (IBS deduzido da CBS, art. 347, § 2º). Retorna a diferença para a carga-alvo. -/
def cargaTeste (p : Params) (reducaoBps : Nat) (combustivel : Bool) : Int :=
  let fator := 10000 - reducaoBps
  let ibsCobrado := 10 * fator / 10000
  let cbsBruta := if combustivel then p.cbsRefBps * fator / 10000
                  else (p.cbsRefBps - 10) * fator / 10000
  let cbsLiquida : Nat := if combustivel then cbsBruta - ibsCobrado else cbsBruta
  let alvo : Nat := p.cbsRefBps * fator / 10000
  (cbsLiquida + ibsCobrado : Nat) - (alvo : Int)

#eval show IO Unit from do
  for r in [0, 1000, 3000, 6000, 10000] do
    for c in [false, true] do
      IO.println s!"redução {r} bps, combustível={c}: desvio da carga-alvo = {cargaTeste {} r c} bps"

/-! ### 2. Produção de efeitos e revogações (arts. 542 a 544) -/

structure Clausula where
  inciso  : String
  artigos : List Nat
  ano     : Nat
  mes     : Nat
  nota    : String := ""
  deriving Repr

/-- Art. 544 (redação da LC 227/2026). A LC 214 foi publicada em 16/01/2025: o 4º mês subsequente é maio. -/
def clausulas544 : List Clausula := [
  { inciso := "I", artigos := List.range' 537 4, ano := 2025, mes := 5, nota := "1º dia do 4º mês após a publicação" },
  { inciso := "II", artigos := [35, 58, 60, 62, 266, 317, 403] ++ List.range' 480 5 ++ [516, 541],
    ano := 2025, mes := 1, nota := "art. 58 caput; art. 60 § 3º" },
  { inciso := "III",
    artigos := List.range' 168 4 ++ List.range' 309 7 ++ [444, 450, 461, 462, 467, 499, 500, 502]
      ++ List.range' 504 4 ++ List.range' 509 7 ++ [517] ++ List.range' 519 16 ++ [542],
    ano := 2027, mes := 1, nota := "art. 450 exceto §§ 1º e 5º" },
  { inciso := "IV", artigos := [446, 447, 449, 450, 464, 465, 474], ano := 2029, mes := 1,
    nota := "art. 450 apenas §§ 1º e 5º" },
  { inciso := "V", artigos := [518, 543], ano := 2033, mes := 1 } ]

/-- Inciso VI: "demais dispositivos" a partir de 1º/1/2026. O art. 544 vigora na publicação. -/
def efeitosDe (art : Nat) : List (Nat × Nat) :=
  (clausulas544.filter (·.artigos.contains art)).map fun c => (c.ano, c.mes)

def efeito (art : Nat) : Nat × Nat :=
  if art == 544 then (2025, 1) else
  match efeitosDe art with
  | []     => (2026, 1)
  | x :: _ => x

def incisoDe (art : Nat) : String :=
  match clausulas544.find? (·.artigos.contains art) with
  | some c => c.inciso
  | none   => "VI (residual)"

structure Revogacao where
  art   : Nat
  ano   : Nat
  mes   : Nat
  alvo  : String
  extinto : String
  deriving Repr

def revogacoes : List Revogacao := [
  { art := 542, ano := 2027, mes := 1, extinto := "PIS/COFINS (e regimes de crédito, ressarcimento e IPI-benefícios)",
    alvo := "LC 7/1970, LC 17/1973, LC 70/1991, Leis 9.363, 10.147, 10.276, 10.637, 10.833, 10.865, 10.925 etc." },
  { art := 543, ano := 2033, mes := 1, extinto := "ICMS e ISS",
    alvo := "DL 406/1968, LC 24/1975 (arts. 1–12, 14, 15), LC 87/1996, LC 116/2003, LC 160/2017, LC 192/2022" } ]

#eval show IO Unit from do
  IO.println "art. : inciso do art. 544 : (ano, mês)"
  for a in List.range' 499 46 do
    IO.println s!"  art. {a} : {incisoDe a} : {efeito a}"
  IO.println s!"artigos em mais de um inciso: {(List.range' 1 544).filter fun a => (efeitosDe a).length > 1}"
  IO.println s!"intervalo 499–541 sem inciso explícito (cai no VI = 2026): {(List.range' 499 43).filter fun a => (efeitosDe a).isEmpty}"
  for r in revogacoes do
    IO.println s!"art. {r.art}: revogação {r.ano}-{r.mes}; efeito do próprio art. = {efeito r.art}; casa={efeito r.art == (r.ano, r.mes)}"

/-- Dependência entre uma norma e o dispositivo de que ela precisa para funcionar. -/
structure Dependencia where
  origem       : String
  requisito    : String
  precisaEm    : Nat   -- primeiro ano em que a origem exige o requisito
  vigenteDesde : Nat
  vigenteAte   : Nat   -- 9999 = sem termo
  deriving Repr

def dependencias : List Dependencia := [
  ⟨"LC 214 art. 342, I", "art. 501 (redução do ICMS 2029–2032)", 2029, (efeito 501).1, 9999⟩,
  ⟨"LC 214 art. 342, II", "art. 508 (redução do ISS 2029–2032)", 2029, (efeito 508).1, 9999⟩,
  ⟨"LC 214 art. 342, III e art. 349, § 1º", "arts. 361–365 (alíq. ref. do IBS fixadas no ano anterior)", 2028, (efeito 361).1, 9999⟩,
  ⟨"LC 214 art. 345, I e art. 349, § 1º", "arts. 353–359 (alíq. ref. da CBS de 2027 fixada em 2026)", 2026, (efeito 353).1, 9999⟩,
  ⟨"LC 214 art. 348, III", "arts. 343 e 346", 2026, (efeito 343).1, 9999⟩,
  ⟨"LC 214 art. 345, II / art. 366", "art. 369 (redução de 2035)", 2034, (efeito 369).1, 9999⟩,
  ⟨"ADCT art. 126, II (extinção do PIS/COFINS)", "CBS instituída (art. 195, V)", 2027, 2026, 9999⟩,
  ⟨"ADCT art. 134, § 3º, I (CIAP dos saldos de ICMS)", "LC 87/1996 art. 20, § 5º", 2033, 1996, 2032⟩,
  ⟨"ADCT art. 134, § 2º (créditos reconhecidos após 2032)", "legislação do ICMS que reconhece o crédito (LC 87)", 2033, 1996, 2032⟩,
  ⟨"ADCT art. 135 (créditos de PIS/COFINS 'vigente na data da extinção')", "Leis 10.637/2002 e 10.833/2003 (arts. revogados em 1º/1/2027)", 2027, 2002, 2026⟩ ]

def dependenciaFalha (d : Dependencia) : Bool :=
  d.precisaEm < d.vigenteDesde || d.vigenteAte < d.precisaEm

#eval show IO Unit from do
  for d in dependencias do
    IO.println s!"{if dependenciaFalha d then "FALHA" else "ok   "} | {d.origem} -> {d.requisito}: precisa em {d.precisaEm}, vigente {d.vigenteDesde}..{d.vigenteAte}"

/-- Cada tributo revogado tem o substituto vigente no mesmo ano (sem lacuna e sem sobreposição além de 2026–2032). -/
theorem substitutos_cobrem_revogacoes :
    anos.all (fun a => (!pisCofinsVigente a || cbsVigente a) && (!icmsIssVigente a || ibsVigente a)) = true := by
  decide

/-! ### 3. Operações que cruzam a virada do ano -/

inductive Tributo where
  | pisCofins | icmsIss | cbs | ibs
  deriving DecidableEq, Repr

def todosTributos : List Tributo := [.pisCofins, .icmsIss, .cbs, .ibs]

inductive TipoAjuste where
  | devolucao | cancelamento | bonificacao | ajustePreco
  deriving DecidableEq, Repr

/-- `original`: estorno proporcional ao débito original (art. 47, §§ 8º e 12; `devolucaoProporcional`).
`vigente`: estorno recalculado pela alíquota do ano do ajuste (leitura ingênua do sistema). -/
inductive Politica where
  | original | vigente
  deriving DecidableEq, Repr

def aliq (p : Params) : Tributo → Nat → Nat
  | .pisCofins, a => pisCofinsBps p a
  | .icmsIss,   a => icmsIssBps p a
  | .cbs,       a => cbsBps p a
  | .ibs,       a => ibsBps p a

def vivo : Tributo → Nat → Bool
  | .pisCofins, a => pisCofinsVigente a
  | .icmsIss,   a => icmsIssVigente a
  | .cbs,       a => cbsVigente a
  | .ibs,       a => ibsVigente a

def debito (p : Params) (t : Tributo) (ano valor : Nat) : Nat :=
  valor * aliq p t ano / 10000

/-- Sem lei vigente no ano do ajuste não há regra de estorno (os arts. 499–541 foram lidos e não trazem ultratividade). -/
def estornoOriginal (p : Params) (t : Tributo) (anoV anoA valor bps : Nat) : Nat :=
  if vivo t anoA then devolucaoProporcional (debito p t anoV valor) bps 10000 else 0

def estornoVigente (p : Params) (t : Tributo) (anoA valor bps : Nat) : Nat :=
  if vivo t anoA then (valor * bps / 10000) * aliq p t anoA / 10000 else 0

def estorno (p : Params) (pol : Politica) (t : Tributo) (anoV anoA valor bps : Nat) : Nat :=
  match pol with
  | .original => estornoOriginal p t anoV anoA valor bps
  | .vigente  => estornoVigente p t anoA valor bps

theorem estorno_original_le (p : Params) (t : Tributo) (anoV anoA valor bps : Nat) (h : bps ≤ 10000) :
    estornoOriginal p t anoV anoA valor bps ≤ debito p t anoV valor := by
  unfold estornoOriginal
  split
  · exact devolucao_proporcional_le _ _ _ h
  · exact Nat.zero_le _

/-- Caixa efetivamente pago por tributo na venda de dezembro de `anoV`. Em 2026 o IBS/CBS ou é
compensado com PIS/COFINS (o caixa de PIS/COFINS cai) ou é dispensado (art. 348, I e § 1º). -/
def caixa (p : Params) (anoV valor : Nat) (disp : Bool) (t : Tributo) : Nat :=
  let k := debito p .cbs anoV valor + debito p .ibs anoV valor
  match t with
  | .pisCofins => if compensaPisCofins anoV && !disp then debito p t anoV valor - k else debito p t anoV valor
  | .cbs | .ibs => if compensaPisCofins anoV && disp then 0 else debito p t anoV valor
  | .icmsIss => debito p t anoV valor

structure Ocorrencia where
  anoVenda   : Nat
  disp       : Bool
  valor      : Nat
  bps        : Nat
  perdaOrig  : Nat  -- caixa pago e não restituível pela política `original`
  ganhoOrig  : Nat  -- estorno sem caixa correspondente (política `original`)
  perdaVig   : Nat
  ganhoVig   : Nat
  deriving Repr

def somaDeltas (p : Params) (pol : Politica) (anoV valor bps : Nat) (disp : Bool) : Nat × Nat :=
  todosTributos.foldl (init := (0, 0)) fun (perda, ganho) t =>
    let esperado : Int := (caixa p anoV valor disp t * bps / 10000 : Nat)
    let d : Int := (estorno p pol t anoV (anoV + 1) valor bps : Nat) - esperado
    if d < 0 then (perda + d.natAbs, ganho) else (perda, ganho + d.natAbs)

def avaliar (p : Params) (anoV : Nat) (disp : Bool) (valor bps : Nat) : Ocorrencia :=
  let (po, go) := somaDeltas p .original anoV valor bps disp
  let (pv, gv) := somaDeltas p .vigente anoV valor bps disp
  { anoVenda := anoV, disp, valor, bps, perdaOrig := po, ganhoOrig := go, perdaVig := pv, ganhoVig := gv }

/-- Controle: ajuste no mesmo ano; mede apenas o ruído de arredondamento entre as duas políticas. -/
def ruidoMesmoAno (p : Params) (anoV valor bps : Nat) : Nat :=
  todosTributos.foldl (init := 0) fun m t =>
    let o : Int := estornoOriginal p t anoV anoV valor bps
    let v : Int := estornoVigente p t anoV valor bps
    max m (o - v).natAbs

def valoresTeste : List Nat := [12345, 1000000, 99999999]
def bpsTeste : List Nat := [1, 2500, 5000, 10000]
def tiposAjuste : List TipoAjuste := [.devolucao, .cancelamento, .bonificacao, .ajustePreco]

structure Resumo where
  virada      : String
  casos       : Nat
  comPerdaOrig: Nat
  comGanhoOrig: Nat
  comAssimVig : Nat   -- política `vigente` perde ou ganha acima do ruído de arredondamento
  maxRuido    : Nat
  deriving Repr

def resumoVirada (p : Params) (anoV : Nat) : Resumo := Id.run do
  let mut r : Resumo := ⟨s!"dez/{anoV} -> jan/{anoV + 1}", 0, 0, 0, 0, 0⟩
  for _t in tiposAjuste do
    for disp in [false, true] do
      for v in valoresTeste do
        for b in bpsTeste do
          let o := avaliar p anoV disp v b
          let ruido := ruidoMesmoAno p anoV v b
          r := { r with casos := r.casos + 1, maxRuido := max r.maxRuido ruido }
          if o.perdaOrig > ruido * 4 then r := { r with comPerdaOrig := r.comPerdaOrig + 1 }
          if o.ganhoOrig > ruido * 4 then r := { r with comGanhoOrig := r.comGanhoOrig + 1 }
          if o.perdaVig + o.ganhoVig > ruido * 4 + o.perdaOrig + o.ganhoOrig then
            r := { r with comAssimVig := r.comAssimVig + 1 }
  return r

#eval show IO Unit from do
  for a in anos.take 7 do
    IO.println (repr (resumoVirada {} a))

-- Devolução integral de R$ 10.000,00 (valor = 1.000.000 centavos): resultados em bps do valor.
#eval show IO Unit from do
  IO.println "virada | disp | perda(orig) ganho(orig) | perda(vig) ganho(vig)   [bps do valor devolvido]"
  for a in anos.take 7 do
    for d in [false, true] do
      if a == 2026 || !d then
        let o := avaliar {} a d 1000000 10000
        IO.println s!"{a}->{a + 1} disp={d} | {o.perdaOrig / 100} {o.ganhoOrig / 100} | {o.perdaVig / 100} {o.ganhoVig / 100}"

/-! ### 4. Apropriação de saldos credores na virada

Estoque comprado em dezembro de Y (crédito à alíquota de Y) e revendido em janeiro de Y+1 (débito à
alíquota de Y+1, com margem). Como IBS, CBS, ICMS e PIS/COFINS não se compensam entre si (art. 47,
§ 1º, I; ADCT arts. 134 e 135), a diferença por tributo é saldo credor preso ou imposto a pagar. -/

def creditoEntrada (p : Params) (creditaCbsIbs2026 : Bool) (t : Tributo) (anoC custo : Nat) : Nat :=
  let onera := !(compensaPisCofins anoC && (t == .cbs || t == .ibs)) || creditaCbsIbs2026
  if vivo t anoC && onera then debito p t anoC custo else 0

def debitoRevenda (p : Params) (t : Tributo) (anoC custo margem : Nat) : Nat :=
  if vivo t (anoC + 1) then debito p t (anoC + 1) (custo + custo * margem / 10000) else 0

/-- Positivo = imposto a pagar; negativo = saldo credor preso. -/
def liquido (p : Params) (cred2026 : Bool) (t : Tributo) (anoC custo margem : Nat) : Int :=
  (debitoRevenda p t anoC custo margem : Int) - creditoEntrada p cred2026 t anoC custo

/-- Menor margem (bps, passo 5) para que o tributo não deixe saldo credor; `none` se nunca. -/
def margemMinima (p : Params) (t : Tributo) (anoC : Nat) : Option Nat := Id.run do
  for m in [0:60001:5] do
    if liquido p false t anoC 1000000 m ≥ 0 then return some m
  return none

#eval show IO Unit from do
  IO.println "margem mínima de revenda para não gerar saldo credor (ICMS/ISS e PIS/COFINS):"
  for a in anos.take 7 do
    for t in [Tributo.pisCofins, .icmsIss] do
      if creditoEntrada {} false t a 1000000 > 0 then
        IO.println s!"  compra dez/{a}, revenda jan/{a + 1}, {repr t}: {margemMinima {} t a}"
  IO.println "descasamento por tributo com margem de 10% (centavos sobre custo 1.000.000; + paga, − saldo credor):"
  for a in anos.take 7 do
    let l := todosTributos.map fun t => (repr t |>.pretty, liquido {} false t a 1000000 1000)
    IO.println s!"  {a}->{a + 1}: {l}"
  IO.println "duplicidade potencial em 2026 -> 2027 se o IBS/CBS de 2026 gerasse crédito além do PIS/COFINS:"
  IO.println s!"  crédito extra = {creditoEntrada {} true .cbs 2026 1000000 + creditoEntrada {} true .ibs 2026 1000000} centavos (R$ 10.000 de compra)"

/-- Saldo credor de ICMS ao fim de 2032: 240 parcelas iguais (ADCT art. 134, § 3º, II). -/
def parcelas (saldo n : Nat) : Nat × Nat := (saldo / n, saldo - saldo / n * n)

#eval show IO Unit from do
  for s in [1000000, 1000001, 999999, 239] do
    IO.println s!"saldo {s}: parcela {(parcelas s 240).1}, resíduo sem parcela = {(parcelas s 240).2}"

/-- Saldo de PIS/COFINS em dezembro de 2026 e compensação do IBS/CBS (art. 348, I e II). -/
structure Apuracao where
  pcDebito  : Nat
  pcCredito : Nat
  recolhido : Nat  -- IBS + CBS recolhidos no período
  deriving Repr

def compensar2026 (a : Apuracao) : Nat × Nat :=
  let devido := a.pcDebito - a.pcCredito
  let usado := min a.recolhido devido
  (usado, a.recolhido - usado)

def saldoCredorPC (a : Apuracao) : Nat := a.pcCredito - a.pcDebito

#eval show IO Unit from do
  let mut n := 0
  let mut excedente := 0
  let mut saldoEExcedente := 0
  for d in [0, 500, 1000, 5000] do
    for c in [0, 300, 1000, 6000] do
      for k in [0, 100, 600, 1000, 6000] do
        let a : Apuracao := ⟨d, c, k⟩
        n := n + 1
        let (_, e) := compensar2026 a
        if e > 0 then excedente := excedente + 1
        if e > 0 && saldoCredorPC a > 0 then saldoEExcedente := saldoEExcedente + 1
  IO.println s!"apurações dez/2026: {n}; com excedente de IBS/CBS (ressarcimento em 60 dias): {excedente}; com excedente e saldo credor de PIS/COFINS simultâneos: {saldoEExcedente}"

/-! ### 5. Consistência com `NaoCumulatividade`

Os arts. 168 a 171 (crédito presumido) só produzem efeitos em 2027 (art. 544, III), mas
`creditoApropriavel` não conhece o ano. -/

def ehPresumido (r : Regime) : Bool := r == .produtorRuralPF || r == .transportadorAutonomoPF

def creditoNoAno (ano : Nat) (op : Operacao) : Nat :=
  if ehPresumido op.regimeFornecedor && ano < (efeito 168).1 then 0 else creditoApropriavel op

#eval show IO Unit from do
  let op : Operacao :=
    { valorCentavos := 1000000, aliquotaBps := 2650, regimeFornecedor := .produtorRuralPF
      regimeAdquirente := .regular, destinacao := .insumoOuRevenda, debitoExtinto := true
      credPresumidoBps := 500 }
  for a in anos.take 3 do
    IO.println s!"{a}: modelo atual = {creditoApropriavel op}; conforme art. 544, III = {creditoNoAno a op}"

end BrTaxChecks.Transicao
