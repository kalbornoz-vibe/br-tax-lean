namespace BrTaxChecks.ServicosFinanceiros

/-!
Regime específico de serviços financeiros do IBS e da CBS (LC 214/2025, arts. 181 a 233, na
redação da LC 227/2026, e Decreto 12.955/2026).

Valores em centavos, alíquotas em basis points (1085 = 10,85%). A alíquota é a soma IBS + CBS,
nacionalmente uniforme (art. 189), fixada por ano pelo art. 233 e mantida a partir de 2034.

Premissas de modelagem (o texto lido não resolve todas as questões):
* O art. 192 não prevê carregamento de base negativa; só os arts. 193, § 3º e 219, § 3º preveem
  carregamento de perdas. O modelo compara as três leituras possíveis (`Compensacao`).
* O tributo da operação, quando é preciso alocá-lo entre receitas de uma mesma apuração, é
  rateado proporcionalmente à receita (art. 202 só prevê rateio para despesas de captação).
-/

/-! ### 1. Alíquota e apuração pela margem financeira -/

/-- Alíquota combinada IBS + CBS dos serviços financeiros (arts. 189 e 233) -/
def aliquotaBps (ano : Nat) : Nat :=
  if ano < 2027 then 0
  else if ano ≤ 2028 then 1085
  else if ano = 2029 then 1100
  else if ano = 2030 then 1115
  else if ano = 2031 then 1130
  else if ano = 2032 then 1150
  else 1250

def tributo (base ano : Nat) : Nat := base * aliquotaBps ano / 10000

theorem aliquota_monotona (a b : Nat) (h : a ≤ b) : aliquotaBps a ≤ aliquotaBps b := by
  unfold aliquotaBps
  repeat' split
  all_goals omega

theorem tributo_mono (b1 b2 ano : Nat) (h : b1 ≤ b2) : tributo b1 ano ≤ tributo b2 ano := by
  unfold tributo
  exact (Nat.le_div_iff_mul_le (by omega)).2
    (Nat.le_trans (Nat.div_mul_le_self _ _) (Nat.mul_le_mul_right _ h))

/-- Período de apuração (mensal) de operações de crédito, câmbio e valores mobiliários (art. 192) -/
structure PeriodoMargem where
  ano      : Nat
  receitas : Nat  -- receitas das operações, sem o principal (art. 192, § 1º)
  captacao : Nat  -- despesas financeiras de captação, sem o principal (art. 192, I e § 2º)
  perdas   : Nat := 0  -- perdas no recebimento de créditos (art. 192, V)
  outras   : Nat := 0  -- demais deduções (art. 192, II, III, IV e VI)
  deriving Repr

def margem (p : PeriodoMargem) : Int :=
  (p.receitas : Int) - p.captacao - p.perdas - p.outras

/-- Leituras possíveis para a margem negativa de um período -/
inductive Compensacao where
  | nenhuma        -- texto do art. 192: base não pode ser negativa e não há carregamento
  | baseNominal    -- carrega a base negativa e a abate da base futura (como o art. 193, § 3º)
  | tributoOrigem  -- carrega o tributo que seria economizado, à alíquota do período de origem
  deriving DecidableEq, Repr

structure Estado where
  carryBase : Nat := 0
  carryTrib : Nat := 0
  deriving Repr

def passo (c : Compensacao) (s : Estado) (p : PeriodoMargem) : Estado × Nat :=
  let m := margem p
  match c with
  | .nenhuma => (s, tributo m.toNat p.ano)
  | .baseNominal =>
      let acc : Int := m - s.carryBase
      if acc ≥ 0 then ({ s with carryBase := 0 }, tributo acc.toNat p.ano)
      else ({ s with carryBase := (-acc).toNat }, 0)
  | .tributoOrigem =>
      if m ≥ 0 then
        let t := tributo m.toNat p.ano
        let u := min t s.carryTrib
        ({ s with carryTrib := s.carryTrib - u }, t - u)
      else ({ s with carryTrib := s.carryTrib + tributo (-m).toNat p.ano }, 0)

/-- Tributo total devido numa sequência de períodos, e o saldo não utilizado ao final -/
def apurar (c : Compensacao) (ps : List PeriodoMargem) : Nat × Estado :=
  ps.foldl (fun (acc : Nat × Estado) p =>
    let (s', t) := passo c acc.2 p
    (acc.1 + t, s')) (0, {})

theorem sem_compensacao_nunca_negativo (s : Estado) (p : PeriodoMargem) :
    (passo .nenhuma s p).2 = tributo (margem p).toNat p.ano := rfl

/-! ### 2. Segregação: regime específico × regime geral e crédito do adquirente -/

inductive Natureza where
  | credito | cambio | tvm | securitizacao | factoring        -- art. 182, I a V
  | leasing | consorcio | gestaoFundos | arranjoPagamento     -- art. 182, VI a IX
  | mercadoInfra | seguro | resseguro | previdencia | capitalizacao
  | intermediacao | ativosVirtuais
  | tarifaBancaria      -- art. 184: tarifas de serviços exclusivos de banco (regime geral)
  | naoFinanceiro       -- art. 184, § 3º: demais serviços do fornecedor (regime geral)
  deriving DecidableEq, Repr

def regimeEspecifico : Natureza → Bool
  | .tarifaBancaria | .naoFinanceiro => false
  | _ => true

/-- Incisos I a V do art. 182, sujeitos à vedação residual do art. 199 -/
def inciso1a5 : Natureza → Bool
  | .credito | .cambio | .tvm | .securitizacao | .factoring => true
  | _ => false

inductive Adquirente where
  | regular
  | regularEspecifico  -- contribuinte regular que também está sujeito ao regime específico
  | simples
  | naoContribuinte
  deriving DecidableEq, Repr

structure Aquisicao where
  nat             : Natureza
  adq             : Adquirente
  ano             : Nat
  valor           : Nat       -- contraprestação (juros, tarifa, prêmio...)
  principalSelic  : Nat := 0  -- juros mínimos expurgados pelo art. 194, II
  tributoPago     : Nat := 0  -- tributo efetivamente pago pelo fornecedor sobre a operação
  ehTarifa        : Bool := false  -- tarifa ou comissão relativa às operações do art. 182, I a V
  despesaDeduzida : Bool := false  -- adquirente do regime específico deduziu a despesa (art. 198)
  pagoCaixa       : Bool := true
  aliqGeralBps    : Nat := 2650
  deriving Repr

/-- Crédito do adquirente: exceção expressa nos arts. 194 a 198, 203, 205, 218, 223, § 1º, 225, § 5º
e 230; vedação nos arts. 197, 199 e 226; regime geral (destaque) nas hipóteses do art. 184. -/
def creditoAdquirente (a : Aquisicao) : Nat :=
  let regularPleno := a.adq == .regular
  let podeCredito := a.adq == .regular || a.adq == .regularEspecifico
  if !podeCredito then 0
  else if !regimeEspecifico a.nat then
    a.valor * a.aliqGeralBps / 10000
  else if a.ehTarifa && inciso1a5 a.nat then
    -- art. 198 e parágrafo único
    if regularPleno || !a.despesaDeduzida then a.tributoPago else 0
  else
    match a.nat with
    | .credito | .securitizacao | .factoring =>
        -- arts. 194 e 196: despesa financeira paga, líquida da parcela da Selic, só para regime regular puro
        if regularPleno && a.pagoCaixa then tributo (a.valor - a.principalSelic) a.ano else 0
    | .cambio | .tvm => 0                      -- art. 199
    | .previdencia => 0                        -- art. 226
    | .seguro | .resseguro | .capitalizacao | .leasing | .consorcio | .arranjoPagamento
    | .mercadoInfra | .ativosVirtuais | .intermediacao | .gestaoFundos =>
        if regularPleno then a.tributoPago else 0
    | _ => 0

theorem tarifa_bancaria_regime_geral : regimeEspecifico .tarifaBancaria = false := rfl

theorem simples_sem_credito (a : Aquisicao) (h : a.adq = .simples) : creditoAdquirente a = 0 := by
  simp [creditoAdquirente, h]

theorem previdencia_sem_credito (a : Aquisicao) (h : a.nat = .previdencia) (hf : a.ehTarifa = false) :
    creditoAdquirente a = 0 := by
  simp [creditoAdquirente, h, hf, regimeEspecifico]

/-! ### 3. Seguros, previdência complementar e capitalização (arts. 223 a 225) -/

/-- Carteira de seguros de um período (regime de caixa). Prêmios e indenizações segregados pelo tipo
de segurado: contribuinte regular (gera crédito, art. 223, § 1º) ou não. -/
structure Seguro where
  ano               : Nat
  premiosNaoContrib : Nat
  premiosContrib    : Nat
  recFinGarantidora : Nat   -- receitas dos ativos garantidores das provisões técnicas
  indenNaoContrib   : Nat   -- sinistros pagos, líquidos de salvados (art. 223, II, a)
  indenContrib      : Nat   -- sinistros pagos a contribuintes regulares: NÃO dedutíveis
  restituicoes      : Nat   -- art. 223, II, b
  intermediacao     : Nat   -- art. 223, II, c
  cosseguroCedido   : Nat   -- art. 223, II, d
  provResgatavel    : Nat   -- art. 223, II, e
  reversaoRetida    : Nat := 0  -- art. 223, § 3º
  deduzIndenContrib : Bool := false  -- erro/arbitragem: deduzir também sinistros de contribuintes
  deriving Repr

/-- Proporção (bps) dos prêmios em operações que não geram crédito (art. 223, I, b) -/
def propNaoCredito (s : Seguro) : Nat :=
  let tot := s.premiosNaoContrib + s.premiosContrib
  if tot = 0 then 0 else s.premiosNaoContrib * 10000 / tot

def baseSeguro (s : Seguro) : Int :=
  let receitas : Int := s.premiosNaoContrib + s.premiosContrib
    + s.recFinGarantidora * propNaoCredito s / 10000 + s.reversaoRetida
  let deducoes : Int := s.indenNaoContrib + (if s.deduzIndenContrib then s.indenContrib else 0)
    + s.restituicoes + s.intermediacao + s.cosseguroCedido + s.provResgatavel
  receitas - deducoes

def tributoSeguro (s : Seguro) : Nat := tributo (baseSeguro s).toNat s.ano

/-- Crédito do segurado contribuinte: tributo pago sobre o seu prêmio (art. 223, § 1º), com o
tributo da seguradora rateado pelos prêmios. -/
def creditoSegurados (s : Seguro) : Nat :=
  let tot := s.premiosNaoContrib + s.premiosContrib
  if tot = 0 then 0 else tributoSeguro s * s.premiosContrib / tot

/-- Crédito nominal que o segurado teria se o destaque fosse `alíquota × prêmio` -/
def creditoNominalSegurados (s : Seguro) : Nat := tributo s.premiosContrib s.ano

/-- Previdência complementar (art. 224), regime de caixa -/
structure Previdencia where
  ano           : Nat
  contribuicoes : Nat
  encargos      : Nat
  provisoes     : Nat   -- art. 224, II, a
  restituicoes  : Nat
  intermediacao : Nat
  indenRisco    : Nat   -- benefícios de risco efetivamente pagos
  reversaoRetida : Nat := 0
  rendimentos   : Nat := 0  -- não integram a base (art. 224, §§ 2º a 4º)
  deriving Repr

def basePrevidencia (p : Previdencia) : Int :=
  (p.contribuicoes : Int) + p.encargos + p.reversaoRetida
    - p.provisoes - p.restituicoes - p.intermediacao - p.indenRisco

/-- Capitalização (art. 225) -/
structure Capitalizacao where
  ano           : Nat
  arrecadacao   : Nat
  prescricao    : Nat
  provisoes     : Nat
  cancelamentos : Nat
  intermediacao : Nat
  reversaoRetida : Nat := 0
  deriving Repr

def baseCapitalizacao (c : Capitalizacao) : Int :=
  (c.arrecadacao : Int) + c.prescricao + c.reversaoRetida
    - c.provisoes - c.cancelamentos - c.intermediacao

/-! ### 4. Buscas combinatórias -/

/-- 4.1 Margem negativa entre exercícios com mudança de alíquota -/
structure RelCompensacao where
  total            : Nat
  baseMenorQueTrib : Nat  -- (desprezando 1 centavo de arredondamento) carregar a base reduz mais o tributo que carregar o tributo
  maxGanhoBase     : Nat
  tribMenorQueBase : Nat  -- (deveria ser 0: alíquota nunca cai)
  semCompSobretrib : Nat  -- sem carregamento paga-se mais que com carregamento do tributo
  maxSobretributo  : Nat
  saldoPerdido     : Nat  -- cenários que terminam com saldo carregado não aproveitado
  exemplos         : List String
  deriving Repr

def anosBusca : List Nat := [2027, 2028, 2029, 2032, 2033, 2034]
def margensBusca : List Int := [-10000, -3000, 0, 5000, 12000]

def buscaCompensacao : RelCompensacao := Id.run do
  let mut r : RelCompensacao := ⟨0, 0, 0, 0, 0, 0, 0, []⟩
  for a1 in anosBusca do
   for a2 in anosBusca do
    for a3 in anosBusca do
     if a1 ≤ a2 && a2 ≤ a3 then
      for m1 in margensBusca do
       for m2 in margensBusca do
        for m3 in margensBusca do
          let mk (a : Nat) (m : Int) : PeriodoMargem :=
            { ano := a, receitas := m.toNat, captacao := (-m).toNat }
          let ps := [mk a1 m1, mk a2 m2, mk a3 m3]
          let (t0, _) := apurar .nenhuma ps
          let (tb, sb) := apurar .baseNominal ps
          let (tt, st) := apurar .tributoOrigem ps
          r := { r with total := r.total + 1 }
          if tb + 1 < tt then
            r := { r with baseMenorQueTrib := r.baseMenorQueTrib + 1
                          maxGanhoBase := Nat.max r.maxGanhoBase (tt - tb)
                          exemplos := if r.exemplos.length < 2 then
                            s!"base<tributo ({tb} vs {tt}): {repr ps}" :: r.exemplos
                            else r.exemplos }
          if tt + 1 < tb then
            r := { r with tribMenorQueBase := r.tribMenorQueBase + 1 }
          if t0 > tt then
            r := { r with semCompSobretrib := r.semCompSobretrib + 1
                          maxSobretributo := Nat.max r.maxSobretributo (t0 - tt) }
          if sb.carryBase > 0 || st.carryTrib > 0 then
            r := { r with saldoPerdido := r.saldoPerdido + 1 }
  return r

#eval buscaCompensacao

/-- 4.2 Provisão deduzida num exercício e revertida em outro (arts. 186, 223, § 3º): a dedução
vale a alíquota do ano da provisão, a reversão é tributada à alíquota do ano da reversão. -/
def efeitoProvisao (anoProv anoRev valor : Nat) : Int :=
  (tributo valor anoRev : Int) - tributo valor anoProv

#eval [(2027, 2033), (2028, 2029), (2032, 2033), (2033, 2034)].map
  fun (a, b) => (a, b, efeitoProvisao a b 1000000)

/-- 4.3 Fronteira tarifa × crédito/spread numa instituição com receitas mistas -/
structure Mista where
  ano            : Nat
  juros          : Nat
  captacao       : Nat
  perdas         : Nat
  tarifa         : Nat
  selicPrincipal : Nat
  pago           : Bool
  alocado        : Bool  -- crédito da tarifa = tributo efetivamente pago (true) ou destaque nominal
  deriving Repr

def baseMista (m : Mista) : Int :=
  (m.juros : Int) + m.tarifa - m.captacao - m.perdas

def tributoBancoMista (m : Mista) : Nat := tributo (baseMista m).toNat m.ano

def creditoCreditoOp (m : Mista) : Nat :=
  creditoAdquirente { nat := .credito, adq := .regular, ano := m.ano, valor := m.juros
                      principalSelic := m.selicPrincipal, pagoCaixa := m.pago }

def tributoAlocadoTarifa (m : Mista) : Nat :=
  let tot := m.juros + m.tarifa
  if tot = 0 then 0 else tributoBancoMista m * m.tarifa / tot

def creditoTarifa (m : Mista) : Nat :=
  let pagoForn := if m.alocado then tributoAlocadoTarifa m else tributo m.tarifa m.ano
  creditoAdquirente { nat := .credito, adq := .regular, ano := m.ano, valor := m.tarifa
                      ehTarifa := true, tributoPago := pagoForn }

structure RelMista where
  total            : Nat
  creditoExcede    : Nat  -- crédito do tomador > tributo recolhido pelo banco
  maxExcesso       : Nat
  excessoNominal   : Nat  -- idem, leitura "destaque nominal" para a tarifa
  maxExcessoNominal : Nat
  semTributoComCredito : Nat  -- banco recolhe zero, tomador credita
  residual         : Nat  -- tributo do banco > crédito do tomador (cumulatividade residual)
  maxResidual      : Nat
  spreadNegativoComTributo : Nat  -- captação+perdas > receitas e ainda assim há tributo pago
  exemplos         : List String
  deriving Repr

def buscaMista : RelMista := Id.run do
  let mut r : RelMista := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, []⟩
  for ano in [2027, 2033] do
   for juros in [0, 1000, 5000, 10000] do
    for cap in [0, 3000, 6000, 12000] do
     for perdas in [0, 1000, 4000] do
      for tarifa in [0, 500, 2000] do
       for selic in [0, 2000, 5000] do
        for pago in [true, false] do
         for alocado in [true, false] do
          let m : Mista := { ano, juros, captacao := cap, perdas, tarifa
                             selicPrincipal := selic, pago, alocado }
          let trib := tributoBancoMista m
          let cred := creditoCreditoOp m + creditoTarifa m
          r := { r with total := r.total + 1 }
          if alocado && cred > trib then
            r := { r with creditoExcede := r.creditoExcede + 1
                          maxExcesso := Nat.max r.maxExcesso (cred - trib)
                          exemplos := if r.exemplos.length < 3 then
                            s!"cred {cred} > trib {trib}: {repr m}" :: r.exemplos else r.exemplos }
          if !alocado && cred > trib then
            r := { r with excessoNominal := r.excessoNominal + 1
                          maxExcessoNominal := Nat.max r.maxExcessoNominal (cred - trib) }
          if trib = 0 && cred > 0 then
            r := { r with semTributoComCredito := r.semTributoComCredito + 1 }
          if alocado && trib > cred then
            r := { r with residual := r.residual + 1
                          maxResidual := Nat.max r.maxResidual (trib - cred) }
          if baseMista m < 0 && trib > 0 then
            r := { r with spreadNegativoComTributo := r.spreadNegativoComTributo + 1 }
  return r

#eval buscaMista

/-- 4.4 Devolução/cancelamento de contrato financeiro. `dedutivel` indica se a restituição reduz a
base do prestador: expresso nos arts. 223, II, b, 224, II, b e 225, II, b; omisso para o art. 192. -/
def dedutivelPorTexto : Natureza → Bool
  | .seguro | .resseguro | .previdencia | .capitalizacao => true
  | _ => false

structure RelDevolucao where
  total        : Nat
  residualPrestador : Nat  -- prestador não recupera o tributo da parcela devolvida
  maxResidual  : Nat
  ganhoAliquota : Nat      -- dedução à alíquota do ano da devolução > tributo recolhido
  maxGanho     : Nat
  exemplos     : List String
  deriving Repr

def buscaDevolucao (lacunaDedutivel : Bool) : RelDevolucao := Id.run do
  let mut r : RelDevolucao := ⟨0, 0, 0, 0, 0, []⟩
  for nat in [Natureza.credito, .factoring, .seguro, .previdencia, .capitalizacao] do
   for anoOrig in [2027, 2029, 2032] do
    for anoDev in [2027, 2029, 2032, 2033] do
     if anoOrig ≤ anoDev then
      for dev in [1000, 5000, 99999] do
        let pago : Nat := tributo dev anoOrig
        let dedutivel := dedutivelPorTexto nat || lacunaDedutivel
        let deducao : Nat := if dedutivel then tributo dev anoDev else 0
        let liquido : Int := (pago : Int) - deducao
        r := { r with total := r.total + 1 }
        if liquido > 0 then
          r := { r with residualPrestador := r.residualPrestador + 1
                        maxResidual := Nat.max r.maxResidual liquido.toNat
                        exemplos := if r.exemplos.length < 2 then
                          s!"{repr nat} {anoOrig}->{anoDev} dev={dev}: residual {liquido}"
                            :: r.exemplos else r.exemplos }
        if liquido < 0 then
          r := { r with ganhoAliquota := r.ganhoAliquota + 1
                        maxGanho := Nat.max r.maxGanho liquido.natAbs }
  return r

#eval buscaDevolucao false
#eval buscaDevolucao true

/-- 4.5 Seguros: sinistralidade alta zera a base do prestador enquanto o segurado contribuinte
mantém o crédito (art. 223, § 1º) -/
structure RelSeguro where
  total              : Nat
  creditoMaiorTributo : Nat  -- crédito nominal do segurado > tributo recolhido pela seguradora
  maxExcesso         : Nat
  creditoSemTributo  : Nat
  indevidoDeducao    : Nat   -- dedução de sinistro de contribuinte reduz tributo abaixo do crédito
  maxIndevido        : Nat
  exemplos           : List String
  deriving Repr

def buscaSeguro : RelSeguro := Id.run do
  let mut r : RelSeguro := ⟨0, 0, 0, 0, 0, 0, []⟩
  for ano in [2027, 2033] do
   for pn in [0, 10000, 50000] do
    for pc in [0, 10000, 50000] do
     for iN in [0, 20000, 60000, 120000] do
      for iC in [0, 20000, 60000] do
       for rf in [0, 5000] do
        for prov in [0, 8000] do
         for dedErr in [false, true] do
          let s : Seguro := { ano, premiosNaoContrib := pn, premiosContrib := pc
                              recFinGarantidora := rf, indenNaoContrib := iN, indenContrib := iC
                              restituicoes := 0, intermediacao := 0, cosseguroCedido := 0
                              provResgatavel := prov, deduzIndenContrib := dedErr }
          let t := tributoSeguro s
          let c := creditoNominalSegurados s
          r := { r with total := r.total + 1 }
          if !dedErr && c > t then
            r := { r with creditoMaiorTributo := r.creditoMaiorTributo + 1
                          maxExcesso := Nat.max r.maxExcesso (c - t)
                          exemplos := if r.exemplos.length < 2 then
                            s!"credito {c} > tributo {t}: {repr s}" :: r.exemplos else r.exemplos }
          if !dedErr && t = 0 && c > 0 then
            r := { r with creditoSemTributo := r.creditoSemTributo + 1 }
          if dedErr && c > t && iC > 0 then
            let s0 := { s with deduzIndenContrib := false }
            let honesto := tributoSeguro s0
            if honesto > t then
              r := { r with indevidoDeducao := r.indevidoDeducao + 1
                            maxIndevido := Nat.max r.maxIndevido (honesto - t) }
  return r

#eval buscaSeguro

end BrTaxChecks.ServicosFinanceiros
