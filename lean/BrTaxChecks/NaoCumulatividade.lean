namespace BrTaxChecks.NaoCumulatividade

/-!
Não cumulatividade do IBS e da CBS (LC 214/2025, arts. 47 a 56).

O modelo é aplicado a cada tributo separadamente: a apropriação é segregada e é vedada a
compensação cruzada entre IBS e CBS (art. 47, § 1º, I). Os períodos de apuração são
tratados como mensais.
-/

/-- Regime tributário do fornecedor / adquirente na cadeia -/
inductive Regime where
  | regular           -- Regime regular de IBS/CBS (art. 47, caput)
  | simplesRegular    -- Optante pelo Simples que exerceu a opção pelo regime regular (art. 47, § 9º)
  | simplesUnificado  -- Optante pelo Simples recolhendo no DAS (art. 47, § 9º)
  | produtorRuralPF   -- Produtor rural não contribuinte (crédito presumido, art. 168)
  | transportadorAutonomoPF -- Transportador autônomo PF/MEI (crédito presumido, art. 169)
  | isentoOuImune     -- Operação imune ou isenta (art. 49)
  | aliquotaZero      -- Operação sujeita à alíquota zero (art. 49)
  | diferido          -- Operação sujeita a diferimento (art. 49)
  | suspenso          -- Operação sujeita a suspensão (arts. 49 e 50)
  deriving DecidableEq, Repr

/-- Classificação do bem ou serviço adquirido -/
inductive Destinacao where
  | insumoOuRevenda     -- Atividade econômica tributada (crédito integral)
  | usoConsumoPessoal   -- Uso e consumo pessoal (vedado, art. 47, caput, c/c art. 57)
  | operacaoIsenta      -- Destinado integralmente a saída imune/isenta (anulação, art. 51)
  | operacaoAliqZero    -- Destinado a saída com alíquota zero (mantém crédito, art. 52)
  deriving DecidableEq, Repr

/-- Operação mercantil individual (valores em centavos, alíquotas em basis points: 2650 = 26,50%) -/
structure Operacao where
  valorCentavos         : Nat
  aliquotaBps           : Nat   -- ex: 2650 = 26,50%
  regimeFornecedor      : Regime
  regimeAdquirente      : Regime
  destinacao            : Destinacao
  debitoExtinto         : Bool  -- Débito extinto por modalidade do art. 27 (art. 47, caput)
  credPresumidoBps      : Nat   -- Crédito presumido ou equivalente devido no Simples (ex: 500 = 5,00%)
  documentoIdoneo       : Bool := true   -- Documento fiscal eletrônico idôneo (art. 47, § 1º, II)
  extincaoImplementada  : Bool := true   -- Alguma modalidade do art. 48 (split ou art. 36) implementada
  destaqueCorreto       : Bool := true   -- IBS/CBS corretamente destacados (art. 48, parágrafo único)
  combustivelEspecifico : Bool := false  -- Combustível em regime específico (art. 47, §§ 4º e 5º)
  suspensaoExigida      : Bool := false  -- Débito suspenso que passou a ser exigido (art. 50)
  saidasIsentasBps      : Nat  := 0      -- Proporção de saídas imunes/isentas do adquirente (art. 51, § 1º)
  excecaoAnulacao       : Bool := false  -- Exportação ou art. 9º, IV e VI (art. 51, § 2º)
  deriving DecidableEq, Repr

/-- Imposto destacado na operação de venda (em centavos) -/
def impostoDestacado (op : Operacao) : Nat :=
  match op.regimeFornecedor with
  | .regular | .simplesRegular | .diferido | .suspenso =>
      (op.valorCentavos * op.aliquotaBps) / 10000
  | .simplesUnificado => (op.valorCentavos * op.credPresumidoBps) / 10000
  | .produtorRuralPF  => 0
  | .transportadorAutonomoPF => 0
  | .isentoOuImune    => 0
  | .aliquotaZero     => 0

/-- Requisito de extinção do débito (art. 47, caput), com as dispensas dos arts. 47, § 4º e 48 -/
def requisitoExtincao (op : Operacao) : Bool :=
  op.debitoExtinto
    || op.combustivelEspecifico
    || (!op.extincaoImplementada && op.destaqueCorreto)

/-- Crédito presumido dos arts. 168 (§§ 1º e 3º) e 169 (§§ 2º e 3º): o percentual `p` incide sobre
o valor líquido `L = P - C`, ou seja `C = p * (P - C)`, logo `C = P * p / (1 + p)` (truncado). -/
def presumidoLiquido (valorPago pBps : Nat) : Nat :=
  valorPago * pBps / (10000 + pBps)

/-- Art. 168, § 8º: o presumido do produtor rural admite ressarcimento; o do transportador
(art. 169, § 7º) só serve para deduzir débitos. -/
def presumidoRessarcivel (r : Regime) : Bool := r != .transportadorAutonomoPF

/-- Percentual do crédito anulado em razão de saídas imunes/isentas (art. 51) -/
def anulacaoBps (op : Operacao) : Nat :=
  if op.excecaoAnulacao then 0
  else if op.destinacao == .operacaoIsenta then 10000
  else min op.saidasIsentasBps 10000

/-- Crédito apropriável antes da anulação do art. 51 -/
def creditoBruto (op : Operacao) : Nat :=
  -- Apenas contribuinte no regime regular (ou Simples que optou por ele) apropria crédito (art. 47, § 9º, I)
  if op.regimeAdquirente != .regular && op.regimeAdquirente != .simplesRegular then
    0
  -- Comprovação por documento fiscal eletrônico idôneo (art. 47, § 1º, II)
  else if !op.documentoIdoneo then
    0
  -- Vedação para uso e consumo pessoal (art. 47, caput, c/c art. 57)
  else if op.destinacao == .usoConsumoPessoal then
    0
  else
    match op.regimeFornecedor with
    | .regular | .simplesRegular =>
        -- Art. 47, § 2º, I: valor destacado e extinto
        if requisitoExtincao op then impostoDestacado op else 0
    | .simplesUnificado =>
        -- Art. 47, § 9º, II: montante equivalente ao devido no regime do Simples
        if requisitoExtincao op then (op.valorCentavos * op.credPresumidoBps) / 10000 else 0
    | .produtorRuralPF | .transportadorAutonomoPF =>
        -- Arts. 168 e 169: crédito presumido sobre o valor líquido (operação menos o crédito)
        presumidoLiquido op.valorCentavos op.credPresumidoBps
    | .suspenso =>
        -- Art. 50: só após a extinção do débito exigido; sem acréscimos legais
        if op.suspensaoExigida && op.debitoExtinto then impostoDestacado op else 0
    | .isentoOuImune | .aliquotaZero | .diferido =>
        -- Art. 49: não permitem apropriação pelo adquirente
        0

/-- Crédito apropriável pelo adquirente conforme arts. 47 a 56 da LC 214/2025 -/
def creditoApropriavel (op : Operacao) : Nat :=
  creditoBruto op * (10000 - anulacaoBps op) / 10000

/-- Saldo líquido a recolher pelo adquirente na etapa 2 (debitoSaida - creditoEntrada).
A alíquota reduzida de saída não estorna o crédito (art. 47, § 10). -/
def saldoLiquidoEtapa2 (opEntrada : Operacao) (valorSaida : Nat) (aliqSaidaBps : Nat) : Int :=
  let debitoSaida : Int := ((valorSaida * aliqSaidaBps) / 10000 : Nat)
  let credito     : Int := (creditoApropriavel opEntrada : Nat)
  debitoSaida - credito

/-- Estorno por perecimento, deterioração, roubo, furto ou extravio (art. 47, § 6º) -/
def creditoAposPerda (credito : Nat) (perdido : Bool) : Nat :=
  if perdido then 0 else credito

/-- Estorno por roubo/furto de ativo imobilizado, proporcional à vida útil (art. 47, § 7º).
`mesesRestantes` e `vidaUtilMeses` seguem as taxas de depreciação do regulamento. -/
def estornoFurtoImobilizado (credito mesesRestantes vidaUtilMeses : Nat) : Nat :=
  if vidaUtilMeses = 0 then credito else credito * min mesesRestantes vidaUtilMeses / vidaUtilMeses

/-- Prazo de 5 anos, contado do primeiro dia do período subsequente à apropriação (art. 54).
Períodos mensais: apropriado no mês `m`, utilizável até o mês `m + 60`. -/
def creditoUtilizavel (mesApropriacao mesAtual : Nat) : Bool :=
  mesAtual ≤ mesApropriacao + 60

/-- Resultado da utilização de créditos na ordem do art. 53 -/
structure Utilizacao where
  abatidoVencidos : Nat  -- inciso I: saldo vencido de períodos anteriores
  abatidoPeriodo  : Nat  -- inciso II: débitos do mesmo período
  remanescente    : Nat  -- inciso III / § 1º: períodos subsequentes ou ressarcimento
  deriving DecidableEq, Repr

/-- Compensação na ordem do art. 53, pelo valor nominal (§ 2º) -/
def utilizar (credito vencidos periodo : Nat) : Utilizacao :=
  let a := min credito vencidos
  let b := min (credito - a) periodo
  { abatidoVencidos := a, abatidoPeriodo := b, remanescente := credito - a - b }

/-- Débito/crédito proporcional na devolução ou cancelamento parcial (art. 47, §§ 8º e 12) -/
def devolucaoProporcional (debito devolvido total : Nat) : Nat :=
  if total = 0 then 0 else debito * devolvido / total

/-- Fornecedor apropria crédito (ou estorna débito) sobre o débito da operação devolvida -/
def creditoFornecedorDevolucao (debito devolvido total : Nat) : Nat :=
  devolucaoProporcional debito devolvido total

/-- Adquirente do regime regular estorna crédito (ou constitui débito) na devolução (§ 12, I) -/
def estornoAdquirenteDevolucao (credito devolvido total : Nat) : Nat :=
  devolucaoProporcional credito devolvido total

/-- Repasse do valor recolhido por split ao fornecedor em até 3 dias úteis (§ 13, I);
o valor repassado não gera crédito (§ 13, II). -/
def repasseSplitNoPrazo (diasUteis : Nat) : Bool := diasUteis ≤ 3

/-! ### Invariantes Econômicos e Busca de Assimetrias -/

/-- Devolução parcial nunca excede o débito/crédito original -/
theorem devolucao_proporcional_le (debito devolvido total : Nat) (h : devolvido ≤ total) :
    devolucaoProporcional debito devolvido total ≤ debito := by
  unfold devolucaoProporcional
  split
  · exact Nat.zero_le _
  · exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm total]; exact Nat.mul_le_mul_left _ h)

/-- Na devolução entre contribuintes regulares, o estorno do adquirente espelha o crédito do fornecedor -/
theorem devolucao_simetrica (valor devolvido total : Nat) :
    estornoAdquirenteDevolucao valor devolvido total = creditoFornecedorDevolucao valor devolvido total :=
  rfl

/-- Invariante 1: Sem crédito presumido especial, o crédito nunca pode exceder o imposto destacado -/
theorem credito_nunca_excede_destaque_sem_presumido (op : Operacao)
    (h : op.regimeFornecedor != .produtorRuralPF && op.regimeFornecedor != .transportadorAutonomoPF) :
    creditoApropriavel op ≤ impostoDestacado op := by
  have hb : creditoBruto op ≤ impostoDestacado op := by
    unfold creditoBruto
    split <;> try omega
    split <;> try omega
    split <;> try omega
    cases hf : op.regimeFornecedor <;> simp_all [impostoDestacado] <;> split <;> omega
  unfold creditoApropriavel
  have h1 : creditoBruto op * (10000 - anulacaoBps op) ≤ creditoBruto op * 10000 :=
    Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  exact Nat.div_le_of_le_mul (by omega)

/-- Invariante 2: uso e consumo pessoal nunca gera crédito (art. 47, caput) -/
theorem uso_consumo_sem_credito (op : Operacao) (h : op.destinacao = .usoConsumoPessoal) :
    creditoApropriavel op = 0 := by
  simp [creditoApropriavel, creditoBruto, h]

/-- Invariante 3: optante do Simples no DAS não apropria crédito (art. 47, § 9º, I) -/
theorem simples_unificado_adquirente_sem_credito (op : Operacao)
    (h : op.regimeAdquirente = .simplesUnificado) :
    creditoApropriavel op = 0 := by
  simp [creditoApropriavel, creditoBruto, h]

/-- Invariante 4: aquisição imune, isenta, alíquota zero ou diferida não gera crédito (art. 49) -/
theorem aquisicao_nao_tributada_sem_credito (op : Operacao)
    (h : op.regimeFornecedor = .isentoOuImune ∨ op.regimeFornecedor = .aliquotaZero
      ∨ op.regimeFornecedor = .diferido) :
    creditoApropriavel op = 0 := by
  rcases h with h | h | h <;> simp [creditoApropriavel, creditoBruto, h]

/-- Invariante 5: a anulação do art. 51 é total quando a saída é imune/isenta, salvo exceções -/
theorem saida_isenta_anula_credito (op : Operacao)
    (hd : op.destinacao = .operacaoIsenta) (he : op.excecaoAnulacao = false) :
    creditoApropriavel op = 0 := by
  simp [creditoApropriavel, anulacaoBps, hd, he]

/-- Invariante 6: a utilização do art. 53 conserva o valor do crédito -/
theorem utilizar_conserva (credito vencidos periodo : Nat) :
    let u := utilizar credito vencidos periodo
    u.abatidoVencidos + u.abatidoPeriodo + u.remanescente = credito := by
  simp only [utilizar]
  omega

/-! ### Busca exaustiva de assimetrias (B2B/B2C, cadeia mista, arredondamento) -/

structure Relatorio where
  total                   : Nat
  creditoMaiorQueDestaque : Nat  -- crédito > imposto destacado (fora crédito presumido)
  creditoSemExtincao      : Nat  -- crédito sem extinção do débito (fora presumido)
  perdaInvoluntaria       : Nat  -- crédito menor que o destaque sem causa legal
  anulacaoLegitima        : Nat  -- perda explicada pelo art. 51
  maxDifArredondamento    : Nat  -- |crédito(v) - crédito(a) - crédito(b)|, a + b = v (centavos)
  exemplos                : List String
  deriving Repr

def todosRegimes : List Regime :=
  [.regular, .simplesRegular, .simplesUnificado, .produtorRuralPF, .transportadorAutonomoPF,
   .isentoOuImune, .aliquotaZero, .diferido, .suspenso]

def todasDestinacoes : List Destinacao :=
  [.insumoOuRevenda, .usoConsumoPessoal, .operacaoIsenta, .operacaoAliqZero]

def ehRegular (r : Regime) : Bool := r == .regular || r == .simplesRegular

/-- Percorre a grade de operações e conta as assimetrias encontradas -/
def buscaAssimetrias : Relatorio := Id.run do
  let mut r : Relatorio := ⟨0, 0, 0, 0, 0, 0, []⟩
  for rf in todosRegimes do
    for ra in todosRegimes do
      for d in todasDestinacoes do
        for ext in [true, false] do
          for v in [1, 99, 10000, 12345] do
            for sb in [0, 3333, 10000] do
              let op : Operacao :=
                { valorCentavos := v, aliquotaBps := 2650, regimeFornecedor := rf
                  regimeAdquirente := ra, destinacao := d, debitoExtinto := ext
                  credPresumidoBps := 500, saidasIsentasBps := sb }
              let c := creditoApropriavel op
              let dest := impostoDestacado op
              let naoPresumido := rf != .produtorRuralPF && rf != .transportadorAutonomoPF
              r := { r with total := r.total + 1 }
              if naoPresumido && c > dest then
                r := { r with creditoMaiorQueDestaque := r.creditoMaiorQueDestaque + 1
                              exemplos := (if r.exemplos.length < 3 then
                                s!"credito>destaque: {repr op}" :: r.exemplos else r.exemplos) }
              if naoPresumido && !ext && c > 0 then
                r := { r with creditoSemExtincao := r.creditoSemExtincao + 1
                              exemplos := (if r.exemplos.length < 3 then
                                s!"credito sem extincao: {repr op}" :: r.exemplos else r.exemplos) }
              -- cadeia regular: toda perda deve ser explicada por uso/consumo ou art. 51
              if ehRegular rf && ehRegular ra && ext && c < dest then
                if d == .usoConsumoPessoal || d == .operacaoIsenta || sb > 0 then
                  r := { r with anulacaoLegitima := r.anulacaoLegitima + 1 }
                else
                  r := { r with perdaInvoluntaria := r.perdaInvoluntaria + 1
                                exemplos := (if r.exemplos.length < 3 then
                                  s!"perda involuntaria: {repr op}" :: r.exemplos else r.exemplos) }
              -- arredondamento: dividir a operação em duas partes
              let a := v / 2
              let c1 := creditoApropriavel { op with valorCentavos := a }
              let c2 := creditoApropriavel { op with valorCentavos := v - a }
              let dif := Int.natAbs ((c : Int) - (c1 + c2 : Nat))
              if dif > r.maxDifArredondamento then
                r := { r with maxDifArredondamento := dif }
  return r

#eval buscaAssimetrias

theorem presumido_liquido_le (v p : Nat) : presumidoLiquido v p ≤ v := by
  unfold presumidoLiquido
  exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm (10000 + p)]; exact Nat.mul_le_mul_left _ (by omega))

/-! ### Cadeias de 3 elos: E1 → E2 → E3 → consumidor/exterior

E1 e E2 vendem, E3 vende ao consumidor final. A devolução parcial ocorre entre E3 e o seu
cliente (B2C) ou entre E3 e E2 (B2B). Os créditos usam `creditoApropriavel`. -/

inductive Saida where
  | tributada | presumidoRural | presumidoTransp | aliqZero | exportacao
  deriving DecidableEq, Repr

inductive Devolucao where
  | nenhuma
  | b2c (bps : Nat)   -- consumidor devolve parte a E3: E3 estorna débito (art. 47, § 8º)
  | b2b (bps : Nat)   -- E3 devolve parte a E2: estorno de crédito e de débito (§ 12)
  deriving DecidableEq, Repr

structure Cenario where
  e1 : Saida
  e2 : Saida
  e3 : Saida
  v  : Nat   -- valor da venda de E1 (centavos)
  m2 : Nat   -- margem de E2 (bps)
  m3 : Nat   -- margem de E3 (bps)
  sb : Nat   -- saídas imunes/isentas de E3 (bps)
  dev : Devolucao
  deriving Repr

def debitoDaSaida (s : Saida) (v : Nat) : Nat :=
  if s == .tributada then v * 2650 / 10000 else 0

def regimeDaSaida : Saida → Regime
  | .tributada       => .regular
  | .presumidoRural  => .produtorRuralPF
  | .presumidoTransp => .transportadorAutonomoPF
  | .aliqZero        => .aliquotaZero
  | .exportacao      => .isentoOuImune

/-- Compra de `forn` por um adquirente regular cuja saída é `saidaAdq` -/
def opElo (forn saidaAdq : Saida) (v sb : Nat) : Operacao :=
  { valorCentavos := v, aliquotaBps := 2650, regimeFornecedor := regimeDaSaida forn
    regimeAdquirente := .regular
    destinacao := if saidaAdq == .aliqZero then .operacaoAliqZero else .insumoOuRevenda
    debitoExtinto := true, credPresumidoBps := 500
    saidasIsentasBps := if saidaAdq == .tributada then sb else 0
    excecaoAnulacao := saidaAdq == .exportacao }

structure Cadeia where
  debitos       : Nat  -- débitos de E1, E2 e E3 após devoluções
  creditos      : Nat  -- créditos de E2 e E3 após devoluções
  presumidos    : Nat  -- créditos presumidos expressamente previstos (arts. 168 e 169)
  retidoTransp  : Nat  -- presumido de transportador que não pode ser ressarcido (art. 169, § 7º)
  desvioPresum  : Nat  -- |C - p * (P - C)| em centavos
  perdaOrdemA   : Int  -- crédito legítimo exato - retido (anulação, depois estorno)
  perdaOrdemB   : Int  -- idem (estorno, depois anulação)
  deriving Repr

def avaliarCadeia (c : Cenario) : Cadeia :=
  let v1 := c.v
  let v2 := v1 + v1 * c.m2 / 10000
  let v3 := v2 + v2 * c.m3 / 10000
  let op2 := opElo c.e1 c.e2 v1 0
  let op3 := opElo c.e2 c.e3 v2 c.sb
  let cr2 := creditoApropriavel op2
  let cr3 := creditoApropriavel op3
  let deb1 := debitoDaSaida c.e1 v1
  let deb2 := debitoDaSaida c.e2 v2
  let deb3 := debitoDaSaida c.e3 v3
  let s := match c.dev with | .nenhuma => 0 | .b2c b => b | .b2b b => b
  let deb3' : Nat := deb3 - devolucaoProporcional deb3 s 10000
  let b2b := match c.dev with | .b2b _ => true | _ => false
  let deb2' : Nat := if b2b then deb2 - devolucaoProporcional deb2 s 10000 else deb2
  let cr3' : Nat := if b2b then cr3 - estornoAdquirenteDevolucao cr3 s 10000 else cr3
  let presum := if c.e1 == .presumidoRural || c.e1 == .presumidoTransp then cr2 else 0
  -- saldo credor de E2 originado em presumido de transportador (não ressarcível)
  let net2 : Int := Int.ofNat deb2' - Int.ofNat cr2
  let retido := if c.e1 == .presumidoTransp && net2 < 0 then Nat.min cr2 (Int.natAbs net2) else 0
  let desvio :=
    if presum > 0 then Int.natAbs (((500 * (v1 - cr2)) / 10000 : Nat) - (cr2 : Int)) else 0
  -- ordem de estorno no adquirente E3 (devolução B2B sobre compra com anulação do art. 51)
  let an := anulacaoBps op3
  let exato := deb2 * (10000 - an) * (10000 - s) / 100000000
  let cA := deb2 * (10000 - an) / 10000
  let retA := cA - devolucaoProporcional cA s 10000
  let c1 := deb2 - devolucaoProporcional deb2 s 10000
  let retB := c1 * (10000 - an) / 10000
  { debitos := deb1 + deb2' + deb3', creditos := cr2 + cr3', presumidos := presum
    retidoTransp := retido, desvioPresum := desvio
    perdaOrdemA := if b2b && c.e2 == .tributada then (exato : Int) - retA else 0
    perdaOrdemB := if b2b && c.e2 == .tributada then (exato : Int) - retB else 0 }

structure Relatorio3 where
  total               : Nat
  creditoExcedeTributo: Nat  -- créditos > débitos + presumidos (sem previsão expressa)
  perdaOrdemA         : Nat  -- cenários em que a ordem A perde crédito legítimo
  perdaOrdemB         : Nat  -- idem, ordem B
  maxPerdaA           : Nat
  maxPerdaB           : Nat
  ordensDivergem      : Nat  -- retA ≠ retB (a ordem do estorno altera o crédito)
  presumidoRetido     : Nat  -- cenários com presumido de transportador retido
  maxDesvioPresumido  : Nat
  exemplos            : List String
  deriving Repr

def buscaCadeias3 : Relatorio3 := Id.run do
  let mut r : Relatorio3 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, []⟩
  let devs := [Devolucao.nenhuma, .b2c 2500, .b2c 5000, .b2b 2500, .b2b 3333, .b2b 5000, .b2b 10000]
  for e1 in [Saida.tributada, .presumidoRural, .presumidoTransp, .aliqZero] do
   for e2 in [Saida.tributada, .aliqZero] do
    for e3 in [Saida.tributada, .aliqZero, .exportacao] do
     for dev in devs do
      for sb in [0, 3333, 10000] do
       for v in [1, 99, 10000, 12345, 99999] do
        for m2 in [0, 1500, 3333] do
         for m3 in [0, 1500, 3333] do
          let c : Cenario := { e1, e2, e3, v, m2, m3, sb, dev }
          let k := avaliarCadeia c
          r := { r with total := r.total + 1 }
          if k.creditos > k.debitos + k.presumidos then
            r := { r with creditoExcedeTributo := r.creditoExcedeTributo + 1
                          exemplos := if r.exemplos.length < 3 then
                            s!"credito>tributo: {repr c}" :: r.exemplos else r.exemplos }
          if k.perdaOrdemA > 0 then
            r := { r with perdaOrdemA := r.perdaOrdemA + 1
                          maxPerdaA := Nat.max r.maxPerdaA k.perdaOrdemA.toNat }
          if k.perdaOrdemB > 0 then
            r := { r with perdaOrdemB := r.perdaOrdemB + 1
                          maxPerdaB := Nat.max r.maxPerdaB k.perdaOrdemB.toNat }
          if k.perdaOrdemA != k.perdaOrdemB then
            r := { r with ordensDivergem := r.ordensDivergem + 1 }
          if k.retidoTransp > 0 then
            r := { r with presumidoRetido := r.presumidoRetido + 1 }
          if k.desvioPresum > r.maxDesvioPresumido then
            r := { r with maxDesvioPresumido := k.desvioPresum }
  return r

#eval buscaCadeias3

end BrTaxChecks.NaoCumulatividade
