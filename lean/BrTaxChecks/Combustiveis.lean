import BrTaxChecks.NaoCumulatividade

namespace BrTaxChecks.Combustiveis

open BrTaxChecks.NaoCumulatividade (Regime devolucaoProporcional creditoAposPerda)

/-!
Regime monofásico *ad rem* de combustíveis (LC 214/2025, arts. 172 a 180; Decreto 12.955/2026,
arts. 259 a 268 e 471 a 479).

Unidades: quantidades em litros (ou kg), alíquotas *ad rem* em milésimos de real por unidade
(900 = R$ 0,900/l) e valores em milésimos de real. Percentuais em basis points.

AVISO: os valores da tabela de alíquotas (`baseCbs`, `baseIbs`, `indicePreco`) são ILUSTRATIVOS.
O texto legal só fixa o método (art. 174) e a banda de 40% a 90% dos biocombustíveis (art. 175, § 1º);
as alíquotas reais são divulgadas por ato do Poder Executivo (CBS) e do CGIBS (IBS).
-/

/-! ### 1. Incidência única *ad rem* (arts. 172 a 176) -/

inductive Combustivel where
  | gasolinaA | eac | diesel | biodiesel | ehc | glp | querosene | oleoCombustivel
  deriving DecidableEq, Repr

def todosCombustiveis : List Combustivel :=
  [.gasolinaA, .eac, .diesel, .biodiesel, .ehc, .glp, .querosene, .oleoCombustivel]

def ehBiocombustivel : Combustivel → Bool
  | .eac | .biodiesel | .ehc => true
  | _ => false

/-- Combustível fóssil de comparação da banda do art. 175, § 1º (Decreto, art. 472, par. único, I).
Simplificação: o EHC é comparado à gasolina C, que não é modelada; usa-se a gasolina A. -/
def fossilComparado : Combustivel → Option Combustivel
  | .eac | .ehc => some .gasolinaA
  | .biodiesel => some .diesel
  | _ => none

inductive Agente where
  | produtorBiocombustivel | refinaria | cpq | upgn | formulador | importador
  | distribuidor | revendedor | consumidorRegular | exportador
  deriving DecidableEq, Repr

/-- Contribuinte do regime específico (art. 176, I a VII). O distribuidor só o é quando atua como
importador (art. 176, § 1º). -/
def ehContribuinte (a : Agente) (comoImportador : Bool := false) : Bool :=
  match a with
  | .produtorBiocombustivel | .refinaria | .cpq | .upgn | .formulador | .importador => true
  | .distribuidor => comoImportador
  | _ => false

/-- Base de cálculo × alíquota específica (art. 173, § 2º) -/
def valorAdRem (qtd aliq : Nat) : Nat := qtd * aliq

def tributoEtapa (qtd aliq : Nat) (a : Agente) : Nat :=
  if ehContribuinte a then valorAdRem qtd aliq else 0

/-- Tributo total ao longo da cadeia: soma do que cada elo recolhe -/
def tributoCadeia (qtd aliq : Nat) (cadeia : List Agente) : Nat :=
  (cadeia.map (tributoEtapa qtd aliq)).sum

theorem tributo_resto_zero (qtd aliq : Nat) (resto : List Agente)
    (hr : ∀ x ∈ resto, ehContribuinte x = false) :
    (resto.map (tributoEtapa qtd aliq)).sum = 0 := by
  induction resto with
  | nil => rfl
  | cons x xs ih =>
    have hx := hr x (by simp)
    have ih' := ih (fun y hy => hr y (by simp [hy]))
    simp [tributoEtapa, hx, ih']

/-- Incidência única: se o primeiro elo é contribuinte e nenhum posterior o é, a cadeia
inteira recolhe exatamente `qtd × aliq`, uma só vez. -/
theorem incidencia_unica (qtd aliq : Nat) (p : Agente) (resto : List Agente)
    (hp : ehContribuinte p = true) (hr : ∀ x ∈ resto, ehContribuinte x = false) :
    tributoCadeia qtd aliq (p :: resto) = valorAdRem qtd aliq := by
  simp [tributoCadeia, tributoEtapa, hp, tributo_resto_zero qtd aliq resto hr]

/-- Cadeia típica refinaria → distribuidora → posto → consumidor regular -/
theorem cadeia_tipica_recolhe_uma_vez (qtd aliq : Nat) :
    tributoCadeia qtd aliq [.refinaria, .distribuidor, .revendedor, .consumidorRegular]
      = qtd * aliq := by
  simp [tributoCadeia, tributoEtapa, ehContribuinte, valorAdRem]

/-! #### Alíquotas por exercício (art. 174) -/

/-- Base CBS 2027 (ILUSTRATIVA), milésimos de real por litro -/
def baseCbs : Combustivel → Nat
  | .gasolinaA => 900 | .eac => 540 | .diesel => 600 | .biodiesel => 360
  | .ehc => 630 | .glp => 300 | .querosene => 500 | .oleoCombustivel => 250

/-- Base IBS pleno (ILUSTRATIVA) -/
def baseIbs : Combustivel → Nat
  | .gasolinaA => 1100 | .eac => 660 | .diesel => 800 | .biodiesel => 480
  | .ehc => 770 | .glp => 400 | .querosene => 600 | .oleoCombustivel => 300

/-- Reajuste acumulado por variação de preço (art. 174, §§ 3º e 6º); ILUSTRATIVO, com queda em 2030 -/
def indicePreco (ano : Nat) : Nat :=
  if ano ≤ 2027 then 10000 else if ano = 2028 then 10600 else if ano = 2029 then 11100
  else if ano = 2030 then 10800 else if ano = 2031 then 11400 else if ano = 2032 then 12000
  else 12500

/-- Teto percentual do IBS: 10% em 2029, 20%, 30%, 40% e 100% a partir de 2033 (art. 174, § 4º) -/
def fatorIbs (ano : Nat) : Nat :=
  if ano < 2029 then 0 else if ano = 2029 then 1000 else if ano = 2030 then 2000
  else if ano = 2031 then 3000 else if ano = 2032 then 4000 else 10000

def aliqCbs (c : Combustivel) (ano : Nat) : Nat := baseCbs c * indicePreco ano / 10000

def aliqIbs (c : Combustivel) (ano : Nat) : Nat :=
  baseIbs c * fatorIbs ano / 10000 * indicePreco ano / 10000

def aliqTotal (c : Combustivel) (ano : Nat) : Nat := aliqCbs c ano + aliqIbs c ano

/-- Banda do art. 175, § 1º: biocombustível entre 40% e 90% da alíquota do fóssil comparado -/
def bandaBiocombustivel (c : Combustivel) (ano : Nat) : Bool :=
  match fossilComparado c with
  | none => true
  | some f =>
      aliqTotal f ano * 4000 ≤ aliqTotal c ano * 10000
        && aliqTotal c ano * 10000 ≤ aliqTotal f ano * 9000

def anosAnalisados : List Nat := [2027, 2028, 2029, 2030, 2031, 2032, 2033, 2034]

theorem banda_respeitada_na_tabela :
    anosAnalisados.all (fun ano => todosCombustiveis.all (fun c => bandaBiocombustivel c ano))
      = true := by decide

/-! ### 2. Crédito na cadeia (art. 180; Decreto, art. 267) -/

inductive Destino where
  | revenda        -- distribuição, comercialização ou revenda (vedado, art. 180, caput)
  | consumoProprio -- insumo/consumo na atividade econômica (art. 180, § 1º)
  | exportacao     -- exportador de combustíveis (art. 180, § 2º)
  deriving DecidableEq, Repr

structure Aquisicao where
  qtd            : Nat
  aliqIncidencia : Nat      -- alíquota *ad rem* vigente na incidência monofásica
  aliqDestacada  : Nat      -- valor por unidade informado no documento fiscal (Decreto, art. 267, § 3º)
  regimeAdq      : Regime
  destino        : Destino
  documentoIdoneo : Bool := true
  deriving DecidableEq, Repr

/-- Crédito da aquisição de combustível. A vedação do art. 180, caput, é absoluta para revenda; para
o demais usos o crédito é limitado a `quantidade × alíquota vigente na incidência` (Decreto, art. 267, § 4º). -/
def creditoComb (a : Aquisicao) : Nat :=
  if a.destino == .revenda then 0
  else if a.regimeAdq != .regular && a.regimeAdq != .simplesRegular then 0
  else if !a.documentoIdoneo then 0
  else min (a.qtd * a.aliqDestacada) (a.qtd * a.aliqIncidencia)

theorem revenda_sem_credito (a : Aquisicao) (h : a.destino = .revenda) : creditoComb a = 0 := by
  simp [creditoComb, h]

theorem credito_limitado_a_incidencia (a : Aquisicao) :
    creditoComb a ≤ a.qtd * a.aliqIncidencia := by
  unfold creditoComb
  repeat' split
  all_goals first | omega | exact Nat.min_le_right _ _

theorem consumo_proprio_credito_integral (a : Aquisicao) (h : a.destino = .consumoProprio)
    (hr : a.regimeAdq = .regular) (hd : a.documentoIdoneo = true)
    (he : a.aliqDestacada = a.aliqIncidencia) :
    creditoComb a = a.qtd * a.aliqIncidencia := by
  simp [creditoComb, h, hr, hd, he]

/-- Simples unificado não apropria crédito de combustível, mesmo para consumo próprio -/
theorem simples_unificado_sem_credito (a : Aquisicao) (h : a.regimeAdq = .simplesUnificado) :
    creditoComb a = 0 := by
  simp [creditoComb, h]

/-- Distribuidora com revenda mista: critério de apuração do crédito sobre a compra única -/
inductive Criterio where
  | fisico    -- crédito só sobre o volume efetivamente consumido na frota própria
  | rotulado  -- crédito sobre o volume que a NF de compra destinou à frota
  | rateio    -- percentual declarado (bps) aplicado ao volume total
  deriving DecidableEq, Repr

structure Mista where
  qtdTotal    : Nat
  frotaRealBps : Nat   -- parcela de fato consumida na frota
  frotaNfBps   : Nat   -- parcela destinada à frota na compra
  rateioBps    : Nat   -- percentual de rateio declarado
  regime       : Regime
  deriving Repr

def volFrota (m : Mista) : Criterio → Nat
  | .fisico   => m.qtdTotal * m.frotaRealBps / 10000
  | .rotulado => m.qtdTotal * m.frotaNfBps / 10000
  | .rateio   => m.qtdTotal * m.rateioBps / 10000

def creditoMista (m : Mista) (aliq : Nat) (k : Criterio) : Nat :=
  creditoComb { qtd := volFrota m k, aliqIncidencia := aliq, aliqDestacada := aliq
                regimeAdq := m.regime, destino := .consumoProprio }

/-- Crédito de qualquer critério nunca excede o tributo pago na compra inteira (revenda inclusa) -/
theorem credito_mista_le_tributo_total (m : Mista) (aliq : Nat) (k : Criterio)
    (h : volFrota m k ≤ m.qtdTotal) : creditoMista m aliq k ≤ m.qtdTotal * aliq := by
  unfold creditoMista
  refine Nat.le_trans (credito_limitado_a_incidencia _) ?_
  exact Nat.mul_le_mul_right _ h

/-! ### 3. Mistura obrigatória e perdas (arts. 178 e 179) -/

/-- Volume de EAC na mistura para `volGasA` litros de gasolina A, com índice `im` (bps) da gasolina C:
`EAC = gasA × IM / (1 − IM)`. Interpretação do `VRBM` do Decreto, art. 265, § 1º, cujo texto completo
da fórmula não consta da AST. -/
def volEac (volGasA im : Nat) : Nat := volGasA * im / (10000 - im)

/-- Retenção do art. 178: a refinaria recolhe o tributo do EAC do percentual obrigatório -/
def retidoSobreEac (volGasA imObrig aliqEac : Nat) : Nat := volEac volGasA imObrig * aliqEac

/-- Art. 179, II: acima do obrigatório a distribuidora recolhe o excedente (positivo); abaixo,
tem ressarcimento do volume misturado a menor (negativo). -/
def ajusteMistura (volGasA imObrig imEfetivo aliqEac : Nat) : Int :=
  ((volEac volGasA imEfetivo : Nat) : Int) * aliqEac
    - ((volEac volGasA imObrig : Nat) : Int) * aliqEac

/-- Retenção mais ajuste = tributo sobre o EAC realmente misturado: o EAC é tributado uma só vez -/
theorem mistura_tributa_volume_efetivo (volGasA imObrig imEfetivo aliqEac : Nat) :
    (retidoSobreEac volGasA imObrig aliqEac : Int) + ajusteMistura volGasA imObrig imEfetivo aliqEac
      = ((volEac volGasA imEfetivo * aliqEac : Nat) : Int) := by
  unfold retidoSobreEac ajusteMistura
  push_cast
  generalize (volEac volGasA imObrig : Int) * aliqEac = x
  generalize (volEac volGasA imEfetivo : Int) * aliqEac = y
  omega

theorem mistura_a_menor_ressarce (volGasA imObrig imEfetivo aliqEac : Nat)
    (h : imEfetivo ≤ imObrig) (hb : imObrig < 10000) :
    ajusteMistura volGasA imObrig imEfetivo aliqEac ≤ 0 := by
  have h1 : volEac volGasA imEfetivo ≤ volEac volGasA imObrig := by
    have hd2 : 0 < 10000 - imObrig := by omega
    unfold volEac
    rw [Nat.le_div_iff_mul_le hd2]
    calc volGasA * imEfetivo / (10000 - imEfetivo) * (10000 - imObrig)
        ≤ volGasA * imEfetivo / (10000 - imEfetivo) * (10000 - imEfetivo) :=
          Nat.mul_le_mul_left _ (by omega)
      _ ≤ volGasA * imEfetivo := Nat.div_mul_le_self _ _
      _ ≤ volGasA * imObrig := Nat.mul_le_mul_left _ h
  unfold ajusteMistura
  have := Nat.mul_le_mul_right aliqEac h1
  omega

/-- Perda na cadeia de quem consome o combustível: estorno integral (art. 47, § 6º) -/
def creditoAposPerdaComb (a : Aquisicao) (perdido : Bool) : Nat :=
  creditoAposPerda (creditoComb a) perdido

/-- Perda parcial: o crédito é mantido na proporção do volume efetivamente utilizado. A revenda
suporta o tributo da perda sem direito a crédito. -/
def creditoAposPerdaParcial (a : Aquisicao) (qtdPerdida : Nat) : Nat :=
  creditoComb a - devolucaoProporcional (creditoComb a) qtdPerdida a.qtd

theorem perda_parcial_revenda_sem_credito (a : Aquisicao) (q : Nat) (h : a.destino = .revenda) :
    creditoAposPerdaParcial a q = 0 := by
  simp [creditoAposPerdaParcial, creditoComb, h]

theorem perda_parcial_le (a : Aquisicao) (q : Nat) :
    creditoAposPerdaParcial a q ≤ creditoComb a := by
  unfold creditoAposPerdaParcial
  omega

/-! ### 4. Busca combinatória de assimetrias -/

structure RelMista where
  total               : Nat
  rotuladoMaiorFisico : Nat   -- NF rotula mais frota do que o consumo real: crédito a mais
  rotuladoMenorFisico : Nat   -- NF rotula menos: crédito perdido (revenda ≠ frota)
  rateioDiverge       : Nat
  maxDifRotulado      : Nat   -- em milésimos de real
  maxDifRateio        : Nat
  excedeTributoTotal  : Nat
  simplesComCredito   : Nat
  exemplos            : List String
  deriving Repr

def fracoesBps : List Nat := [0, 1, 2500, 5000, 9999, 10000]

def buscaRevendaMista : RelMista := Id.run do
  let mut r : RelMista := ⟨0, 0, 0, 0, 0, 0, 0, 0, []⟩
  for q in [1000, 12345, 100000] do
   for real in fracoesBps do
    for nf in fracoesBps do
     for rat in fracoesBps do
      for aliq in [600, 900, 1620] do
       for reg in [Regime.regular, .simplesUnificado] do
        let m : Mista := { qtdTotal := q, frotaRealBps := real, frotaNfBps := nf
                           rateioBps := rat, regime := reg }
        let cf := creditoMista m aliq .fisico
        let cn := creditoMista m aliq .rotulado
        let cr := creditoMista m aliq .rateio
        r := { r with total := r.total + 1 }
        if reg == .simplesUnificado && (cf > 0 || cn > 0 || cr > 0) then
          r := { r with simplesComCredito := r.simplesComCredito + 1 }
        if cn > cf then
          r := { r with rotuladoMaiorFisico := r.rotuladoMaiorFisico + 1
                        exemplos := if r.exemplos.length < 2 then
                          s!"rotulado>fisico: {repr m} aliq={aliq}" :: r.exemplos else r.exemplos }
        if cn < cf then
          r := { r with rotuladoMenorFisico := r.rotuladoMenorFisico + 1 }
        if cr != cf then
          r := { r with rateioDiverge := r.rateioDiverge + 1 }
        r := { r with maxDifRotulado := Nat.max r.maxDifRotulado (Int.natAbs ((cn : Int) - cf))
                      maxDifRateio := Nat.max r.maxDifRateio (Int.natAbs ((cr : Int) - cf)) }
        if cn > q * aliq || cr > q * aliq || cf > q * aliq then
          r := { r with excedeTributoTotal := r.excedeTributoTotal + 1 }
  return r

#eval buscaRevendaMista

structure RelExercicios where
  pares              : Nat
  altas              : Nat
  quedas             : Nat
  iguais             : Nat
  maxAssimetriaPor1000l : Nat   -- |qtd × (a1 − a0)| para 1.000 l, milésimos de real
  capDestaqueMorde   : Nat      -- NF com alíquota > incidência: o teto do § 4º reduz o crédito
  ajusteMisturaDifMax : Nat     -- ressarcir a a0 vs recolher a a1 sobre o mesmo volume de EAC
  fossilBandaFora    : Nat      -- exercícios em que a banda do art. 175, § 1º é violada
  exemplos           : List String
  deriving Repr

def buscaExercicios : RelExercicios := Id.run do
  let mut r : RelExercicios := ⟨0, 0, 0, 0, 0, 0, 0, 0, []⟩
  for c in todosCombustiveis do
   for ano in anosAnalisados do
    if !bandaBiocombustivel c ano then
      r := { r with fossilBandaFora := r.fossilBandaFora + 1 }
    for q in [1000, 12345] do
     let a0 := aliqTotal c ano
     let a1 := aliqTotal c (ano + 1)
     r := { r with pares := r.pares + 1 }
     if a1 > a0 then r := { r with altas := r.altas + 1 }
     else if a1 < a0 then
       r := { r with quedas := r.quedas + 1
                     exemplos := if r.exemplos.length < 2 then
                       s!"queda {repr c} {ano}->{ano+1}: {a0} -> {a1}" :: r.exemplos else r.exemplos }
     else r := { r with iguais := r.iguais + 1 }
     let dif := Int.natAbs ((q * a1 : Nat) - (q * a0 : Nat) : Int)
     if q == 1000 && dif > r.maxAssimetriaPor1000l then
       r := { r with maxAssimetriaPor1000l := dif }
     -- NF destaca alíquota corrente (a1) sobre estoque tributado a a0
     let a : Aquisicao := { qtd := q, aliqIncidencia := a0, aliqDestacada := a1
                            regimeAdq := .regular, destino := .consumoProprio }
     if creditoComb a < q * a1 then
       r := { r with capDestaqueMorde := r.capDestaqueMorde + 1 }
     -- EAC divergente: ressarcimento (a0) vs recolhimento por desvio (a1)
     if c == .eac then
       let vol := volEac q 3000
       let d := Int.natAbs ((vol * aliqTotal .eac (ano + 1) : Nat) - (vol * aliqTotal .eac ano : Nat) : Int)
       r := { r with ajusteMisturaDifMax := Nat.max r.ajusteMisturaDifMax d }
  return r

#eval buscaExercicios

/-- Cruzamento: revenda mista com estoque que atravessa o exercício. Mede, por cenário, a distância
entre o crédito pelo critério da NF a `a0` (lei) e o crédito sobre o consumo físico repostos a `a1`. -/
def buscaMistaEntreExercicios : Nat × Nat × Nat := Id.run do
  let mut total := 0
  let mut diverge := 0
  let mut maxDif := 0
  for c in [Combustivel.diesel, .gasolinaA, .biodiesel] do
   for ano in anosAnalisados do
    for real in fracoesBps do
     for nf in fracoesBps do
      let m : Mista := { qtdTotal := 100000, frotaRealBps := real, frotaNfBps := nf
                         rateioBps := real, regime := .regular }
      let lei := creditoMista m (aliqTotal c ano) .rotulado
      let reposicao := creditoMista m (aliqTotal c (ano + 1)) .fisico
      total := total + 1
      if lei != reposicao then diverge := diverge + 1
      maxDif := Nat.max maxDif (Int.natAbs ((lei : Int) - reposicao))
  return (total, diverge, maxDif)

#eval buscaMistaEntreExercicios

end BrTaxChecks.Combustiveis
