import BrTaxChecks.NaoCumulatividade

namespace BrTaxChecks.PlanosSaude

open BrTaxChecks.NaoCumulatividade

/-!
Regime específico de planos de assistência à saúde (LC 214/2025, arts. 234 a 243;
Decreto 12.955/2026, arts. 330 a 346).

Mapeamento dos dispositivos (o texto-fonte difere da numeração informalmente citada):
* art. 235 — base de cálculo: contraprestações/prêmios recebidos (caixa) + receitas financeiras
  liquidadas, menos indenizações pagas, cancelamentos, intermediação, taxa de administração e
  corresponsabilidade cedida;
* art. 237 — alíquota de referência reduzida em 60%;
* art. 238 — vedação de crédito ao adquirente, salvo art. 57, § 3º, IV, "f" (acordo/convenção
  coletiva), com crédito = débitos pagos pela operadora × proporção, excluída a parcela repassada
  aos empregados;
* art. 239 — obrigação acessória (não é regra de crédito);
* art. 301 da LC / Dec. art. 333 — base negativa é deduzida das bases positivas posteriores,
  sem atualização;
* art. 302 da LC / Dec. art. 334 — crédito sobre aquisições, salvo se há dedução da base;
* Dec. art. 205, par. único — glosas médicas não pagas não integram a base do prestador.

Valores em centavos; alíquotas em basis points; períodos mensais (Dec. art. 331).
-/

/-! ### 1. Base de cálculo específica (art. 235) -/

structure Periodo where
  contraprestacoes : Nat  -- prêmios e contraprestações efetivamente recebidos (caixa), inclui coparticipação
  recFinanceiras   : Nat  -- receitas financeiras dos ativos garantidores efetivamente liquidadas (§ 4º)
  indenizacoes     : Nat  -- indenizações por eventos ocorridos efetivamente pagas (caixa)
  cancelamentos    : Nat  -- cancelamentos e restituições de prêmios já computados (II, b)
  intermediacao    : Nat  -- serviços de intermediação (II, c)
  taxaAdm          : Nat  -- taxa de administração a administradoras de benefícios (II, d)
  corrCedida       : Nat  -- corresponsabilidade cedida (§ 2º)
  deriving Repr, DecidableEq

def receitas (p : Periodo) : Nat := p.contraprestacoes + p.recFinanceiras

def deducoes (p : Periodo) : Nat :=
  p.indenizacoes + p.cancelamentos + p.intermediacao + p.taxaAdm + p.corrCedida

/-- Base apurada, que pode ser negativa em meses de pico de sinistralidade -/
def baseBruta (p : Periodo) : Int := (receitas p : Int) - (deducoes p : Int)

/-- Modelo "piso zero": base negativa descartada, sem carregamento -/
def basePisoZero (p : Periodo) : Nat := (baseBruta p).toNat

/-- Alíquota reduzida em 60% (art. 237) -/
def aliquotaReduzidaBps (refBps : Nat) : Nat := refBps * 4000 / 10000

def debito (base refBps : Nat) : Nat := base * aliquotaReduzidaBps refBps / 10000

/-! ### 2. Carregamento da base negativa (Dec. art. 333 / LC art. 301) -/

/-- Um passo: dado o saldo negativo carregado `c` e a base `b`, devolve (base tributável, novo saldo) -/
def passoCarry (c : Nat) (b : Int) : Nat × Nat :=
  if b - (c : Int) ≥ 0 then ((b - (c : Int)).toNat, 0) else (0, (-(b - (c : Int))).toNat)

def apurarComCarry : Nat → List Int → List Nat × Nat
  | c, [] => ([], c)
  | c, b :: bs =>
      let r := passoCarry c b
      let rest := apurarComCarry r.2 bs
      (r.1 :: rest.1, rest.2)

/-! ### 3. Créditos: vedação sobre o que foi deduzido (Dec. art. 334) -/

structure Despesa where
  valor          : Nat
  deduzidaDaBase : Bool
  destinacao     : Destinacao := .insumoOuRevenda
  deriving Repr

/-- Crédito sobre aquisição da própria operadora: zero se já houve dedução da base; caso contrário
aplica-se a regra geral dos arts. 47 a 56, à alíquota cheia do fornecedor -/
def creditoDespesa (d : Despesa) (aliqFornecedorBps : Nat) : Nat :=
  if d.deduzidaDaBase then 0
  else creditoApropriavel
    { valorCentavos := d.valor, aliquotaBps := aliqFornecedorBps, regimeFornecedor := .regular
      regimeAdquirente := .regular, destinacao := d.destinacao, debitoExtinto := true
      credPresumidoBps := 0 }

/-! ### 4. Adquirente pessoa jurídica (art. 238 e par. único; art. 57) -/

structure PlanoEmpresarial where
  debitoOperadora      : Nat   -- débitos de IBS/CBS pagos pela operadora no período
  proporcaoBps         : Nat   -- proporção do contrato no total (alínea "b" truncada na fonte: premissa)
  repasseEmpregadoBps  : Nat   -- parcela do ônus repassada aos empregados (inc. II)
  convencaoCompulsoria : Bool  -- cláusula compulsória em acordo/convenção coletiva (Dec. art. 63, § 1º, VI)
  debitoExtinto        : Bool  -- débito da operadora apurado e extinto (Dec. art. 337, VI)
  adquirente           : Regime
  deriving Repr

def creditoPlanoEmpresarial (p : PlanoEmpresarial) : Nat :=
  if p.adquirente != .regular && p.adquirente != .simplesRegular then 0
  else if !p.convencaoCompulsoria then 0       -- caput do art. 238: vedado (uso/consumo pessoal)
  else if !p.debitoExtinto then 0
  else p.debitoOperadora * min p.proporcaoBps 10000 / 10000 * (10000 - min p.repasseEmpregadoBps 10000) / 10000

/-! ### Invariantes -/

theorem base_piso_zero_le_receitas (p : Periodo) : basePisoZero p ≤ receitas p := by
  unfold basePisoZero baseBruta; omega

theorem base_piso_zero_nula_se_deducoes_cobrem (p : Periodo) (h : receitas p ≤ deducoes p) :
    basePisoZero p = 0 := by
  unfold basePisoZero baseBruta; omega

theorem passo_conserva (c : Nat) (b : Int) :
    ((passoCarry c b).1 : Int) - ((passoCarry c b).2 : Int) = b - (c : Int) := by
  unfold passoCarry; split <;> omega

theorem passo_le_piso_zero (c : Nat) (b : Int) : (passoCarry c b).1 ≤ b.toNat := by
  unfold passoCarry; split <;> omega

theorem credito_zero_se_deduzida (d : Despesa) (a : Nat) (h : d.deduzidaDaBase = true) :
    creditoDespesa d a = 0 := by
  simp [creditoDespesa, h]

theorem credito_despesa_le_destaque (d : Despesa) (a : Nat) :
    creditoDespesa d a ≤ d.valor * a / 10000 := by
  unfold creditoDespesa
  split
  · exact Nat.zero_le _
  · have := credito_nunca_excede_destaque_sem_presumido
      { valorCentavos := d.valor, aliquotaBps := a, regimeFornecedor := .regular
        regimeAdquirente := .regular, destinacao := d.destinacao, debitoExtinto := true
        credPresumidoBps := 0 } (by simp)
    simpa [impostoDestacado] using this

theorem plano_sem_convencao_sem_credito (p : PlanoEmpresarial) (h : p.convencaoCompulsoria = false) :
    creditoPlanoEmpresarial p = 0 := by
  simp [creditoPlanoEmpresarial, h]

theorem plano_credito_le_debito (p : PlanoEmpresarial) :
    creditoPlanoEmpresarial p ≤ p.debitoOperadora := by
  unfold creditoPlanoEmpresarial
  split
  · exact Nat.zero_le _
  split
  · exact Nat.zero_le _
  split
  · exact Nat.zero_le _
  · calc p.debitoOperadora * min p.proporcaoBps 10000 / 10000 * (10000 - min p.repasseEmpregadoBps 10000) / 10000
        ≤ p.debitoOperadora * min p.proporcaoBps 10000 / 10000 := by
          apply Nat.div_le_of_le_mul
          exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) (Nat.le_of_eq (Nat.mul_comm _ _))
      _ ≤ p.debitoOperadora := by
          apply Nat.div_le_of_le_mul
          exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.min_le_right _ _)) (Nat.le_of_eq (Nat.mul_comm _ _))

/-! ### Busca 1: sinistralidade, coparticipação e base negativa -/

/-- Multiplicador de sinistralidade (bps) por padrão de sazonalidade e mês (0 a 5) -/
def multiplicador (padrao m : Nat) : Nat :=
  match padrao with
  | 0 => 10000                                        -- plano
  | 1 => if m = 2 then 15000 else 8000                -- pico no mês 2
  | 2 => if m = 5 then 15000 else 8000                -- pico no último mês (saldo não recuperado)
  | _ => if m % 2 = 0 then 13000 else 7000            -- sazonal

def serie (prem sinBps copartBps padrao adminBps : Nat) : List Periodo :=
  (List.range 6).map fun m =>
    let ind := prem * (sinBps * multiplicador padrao m / 10000) / 10000
    { contraprestacoes := prem + ind * copartBps / 10000, recFinanceiras := 0
      indenizacoes := ind, cancelamentos := 0
      intermediacao := prem * adminBps / 10000, taxaAdm := 0, corrCedida := 0 }

structure Relatorio1 where
  total              : Nat
  cenariosComNegativo: Nat  -- séries com ao menos um mês de base negativa
  mesesNegativos     : Nat
  sobretributacaoP0  : Nat  -- séries em que o piso zero tributa mais que o carregamento
  maxSobretributacao : Nat  -- centavos, soma do horizonte
  saldoNaoRecuperado : Nat  -- séries que terminam o horizonte com saldo negativo não utilizado
  maxSaldoFinal      : Nat
  saldoCredor        : Nat  -- séries em que créditos de despesas administrativas excedem o débito
  divergeCoparticip  : Nat  -- séries em que tratar coparticipação como dedução líquida altera a base
  divergeInconsistente : Nat -- séries em que deduzir bruto sem computar a coparticipação altera a base
  maxDivInconsistente  : Nat -- maior diferença mensal (centavos)
  exemplos           : List String
  deriving Repr

def buscaSinistralidade : Relatorio1 := Id.run do
  let mut r : Relatorio1 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, []⟩
  for sin in [4000, 8000, 10000, 12000, 15000] do
   for cop in [0, 1000, 2000] do
    for pad in [0, 1, 2, 3] do
     for adm in [0, 500] do
      let prem := 100000
      let s := serie prem sin cop pad adm
      let bases := s.map baseBruta
      let p0 := (s.map basePisoZero).foldl (· + ·) 0
      let (tribs, saldo) := apurarComCarry 0 bases
      let p1 := tribs.foldl (· + ·) 0
      let neg := (bases.filter (· < 0)).length
      -- despesas administrativas não deduzidas (15% do prêmio) com crédito à alíquota cheia de 26,50%
      let credAdm := (s.map fun _ => creditoDespesa { valor := prem * 15 / 100, deduzidaDaBase := false } 2650).foldl (· + ·) 0
      let deb1 := (tribs.map fun b => debito b 2650).foldl (· + ·) 0
      -- coparticipação como redutora da indenização (alternativa) em vez de contraprestação
      let altLiquido := s.map fun p =>
        let cp := p.indenizacoes * cop / 10000
        baseBruta { p with contraprestacoes := p.contraprestacoes - cp, indenizacoes := p.indenizacoes - cp }
      -- inconsistente: deduz a indenização bruta mas não computa a coparticipação como receita
      let altInconsistente := s.map fun p =>
        baseBruta { p with contraprestacoes := p.contraprestacoes - p.indenizacoes * cop / 10000 }
      r := { r with total := r.total + 1 }
      if neg > 0 then
        r := { r with cenariosComNegativo := r.cenariosComNegativo + 1
                      mesesNegativos := r.mesesNegativos + neg
                      exemplos := if r.exemplos.length < 3 then
                        s!"sin={sin} cop={cop} padrao={pad} adm={adm}: p0={p0} carry={p1} saldoFinal={saldo}" :: r.exemplos
                      else r.exemplos }
      if p0 > p1 then
        r := { r with sobretributacaoP0 := r.sobretributacaoP0 + 1
                      maxSobretributacao := Nat.max r.maxSobretributacao (p0 - p1) }
      if saldo > 0 then
        r := { r with saldoNaoRecuperado := r.saldoNaoRecuperado + 1
                      maxSaldoFinal := Nat.max r.maxSaldoFinal saldo }
      if credAdm > deb1 then
        r := { r with saldoCredor := r.saldoCredor + 1 }
      if altLiquido != bases then
        r := { r with divergeCoparticip := r.divergeCoparticip + 1 }
      if altInconsistente != bases then
        r := { r with divergeInconsistente := r.divergeInconsistente + 1
                      maxDivInconsistente := Nat.max r.maxDivInconsistente
                        (((bases.zip altInconsistente).map fun (a, b) => (a - b).natAbs).foldl Nat.max 0) }
  return r

#eval buscaSinistralidade

/-! ### Busca 2: glosas médicas estornadas em exercícios distintos

Origem do gasto glosado: dedução da base (assistencial) ou crédito (despesa administrativa não
deduzida). A glosa só importa após o pagamento (regime de caixa; antes dele ela não gera
dedução). O impacto ideal é o do mundo em que o valor nunca teria sido pago. -/

inductive Origem where
  | deduzida | creditada
  deriving DecidableEq, Repr

inductive Tratamento where
  | ignorar               -- recuperação não reflete na apuração
  | addBackMesRecuperacao -- soma à base do mês em que a glosa é recuperada
  | estornoCredito        -- estorna crédito pelo valor nominal original
  | retroativo            -- reabre o mês de origem, tributo complementar à alíquota de origem
  deriving DecidableEq, Repr

def impactoIdeal (o : Origem) (g aliq0 : Nat) : Nat :=
  match o with
  | .deduzida => g * aliquotaReduzidaBps aliq0 / 10000
  | .creditada => g * aliq0 / 10000

def impactoReal (t : Tratamento) (g aliq0 aliq1 : Nat) : Nat :=
  match t with
  | .ignorar => 0
  | .addBackMesRecuperacao => g * aliquotaReduzidaBps aliq1 / 10000
  | .estornoCredito => g * aliq0 / 10000
  | .retroativo => g * aliquotaReduzidaBps aliq0 / 10000

structure ResumoGlosa where
  tratamento : Tratamento
  origem     : Origem
  total      : Nat
  exato      : Nat
  subTributa : Nat  -- imposto recolhido menor que o ideal (dupla dedução / crédito retido)
  sobreTrib  : Nat  -- imposto maior que o ideal (perda)
  maxSub     : Nat
  maxSobre   : Nat
  subCross   : Nat  -- subtributação apenas em exercícios distintos
  sobreCross : Nat
  deriving Repr

def resumoGlosa (t : Tratamento) (o : Origem) : ResumoGlosa := Id.run do
  let mut r : ResumoGlosa := ⟨t, o, 0, 0, 0, 0, 0, 0, 0, 0⟩
  for m0 in [10, 11] do
   for k in [1, 2, 13] do
    for rate1 in [2650, 2800, 2500] do
     for g in [100, 999, 50000] do
      let aliq0 := 2650
      let cross := (m0 + k) / 12 != m0 / 12
      let aliq1 := if cross then rate1 else aliq0
      let ideal := impactoIdeal o g aliq0
      let real := impactoReal t g aliq0 aliq1
      r := { r with total := r.total + 1 }
      if real == ideal then
        r := { r with exato := r.exato + 1 }
      else if real < ideal then
        r := { r with subTributa := r.subTributa + 1
                      maxSub := Nat.max r.maxSub (ideal - real)
                      subCross := r.subCross + (if cross then 1 else 0) }
      else
        r := { r with sobreTrib := r.sobreTrib + 1
                      maxSobre := Nat.max r.maxSobre (real - ideal)
                      sobreCross := r.sobreCross + (if cross then 1 else 0) }
  return r

def buscaGlosas : List ResumoGlosa :=
  [Tratamento.ignorar, .addBackMesRecuperacao, .estornoCredito, .retroativo].flatMap fun t =>
    [Origem.deduzida, .creditada].map fun o => resumoGlosa t o

#eval buscaGlosas

end BrTaxChecks.PlanosSaude
