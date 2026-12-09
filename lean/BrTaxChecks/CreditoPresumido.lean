import BrTaxChecks.NaoCumulatividade

namespace BrTaxChecks.CreditoPresumido

open BrTaxChecks.NaoCumulatividade

/-!
Créditos presumidos de IBS e CBS (LC 214/2025, arts. 168 a 171) e a sua interação com os arts. 47,
49, 51, 52 e 53 (destino posterior do bem, estornos e ressarcimento).

Convenções: valores em centavos, percentuais e alíquotas em basis points, tributos segregados
(art. 47, § 1º, I). A cadeia tem três elos: E1 (fornecedor não contribuinte ou coletor/pessoa física)
→ E2 (adquirente que apropria o presumido) → E3 (adquirente de E2, regime regular). Os períodos são
dois: no 1º E2 apropria o crédito e vende; no 2º ocorre o evento (devolução ou perda).

Premissas de modelagem (não literais na lei): o estorno da devolução/perda incide sobre o presumido
efetivamente apropriado; o art. 53 não fixa ordem entre classes de crédito, de modo que o limite de
ressarcimento adotado é o mais favorável ao contribuinte (créditos não ressarcíveis consomem os
débitos primeiro); a Seção X (arts. 39 e 40, ressarcimento) foi lida e não altera `capRess`: ela só fixa prazos e
juros (ver `TeoremasBrechas.Ressarcimento`).
-/

inductive Fonte where
  | produtorRural   -- art. 168
  | transportador   -- art. 169
  | residuos        -- art. 170
  | usado           -- art. 171
  deriving DecidableEq, Repr

inductive Tipo where
  | comercial       -- adquirente comercial comum (revende sem transformar)
  | agroindustria   -- transforma o bem adquirido
  | cooperativa     -- recebe de associados (arts. 168, § 9º, e 169, § 8º)
  deriving DecidableEq, Repr

/-- Destino do bem na saída do adquirente -/
inductive Destino where
  | tributada       -- revenda tributada normal
  | exportacao      -- art. 51, § 2º, I (sem anulação)
  | aliqZero        -- art. 52 (crédito mantido)
  | isenta          -- imune/isenta (art. 51: anulação)
  deriving DecidableEq, Repr

/-- Evento do período seguinte; `d` em basis points do bem/operação -/
inductive Evento where
  | nenhum
  | devolucaoCompra (d : Nat)  -- adquirente devolve parte do bem ao fornecedor (art. 47, § 12, I)
  | devolucaoVenda (d : Nat)   -- E3 devolve parte a E2 (art. 47, §§ 8º e 12)
  | perda (d : Nat)            -- perecimento, furto, roubo ou extravio (art. 47, § 6º)
  deriving DecidableEq, Repr

inductive Tributo where
  | ibs | cbs
  deriving DecidableEq, Repr

structure Par where
  ibs : Nat
  cbs : Nat
  deriving DecidableEq, Repr

def Par.get (p : Par) : Tributo → Nat
  | .ibs => p.ibs
  | .cbs => p.cbs

/-- Alíquotas de venda (somam os 26,50% usados em `NaoCumulatividade`) -/
def aliq : Tributo → Nat
  | .ibs => 1770
  | .cbs => 880

def mulBps (x b : Nat) : Nat := x * b / 10000

def absDif (a b : Nat) : Nat := if a ≥ b then a - b else b - a

/-! ### Elegibilidade (quem pode apropriar) -/

structure Condicoes where
  retornoBeneficiamento : Bool := false -- art. 168, § 9º: bem enviado à cooperativa e devolvido ao associado
  freteEmbutido         : Bool := false -- art. 169, § 1º, II: transporte embutido no valor da operação
  coletorIncentivado    : Bool := true  -- art. 170, § 1º, II: fornecedor é coletor incentivado
  bemVedado170          : Bool := false -- art. 170, § 3º: agrotóxicos, pneus, pilhas etc.
  deriving DecidableEq, Repr

/-- Premissas por tipo: o art. 170 exige "utilização em processo de destinação final" (o revendedor
puro não a realiza) e o art. 171 exige aquisição "para revenda" (o transformador não revende o bem
usado em sua integralidade, cf. Dec. 12.955, art. 258, § 8º). -/
def elegivel (t : Tipo) (f : Fonte) (k : Condicoes) : Bool :=
  match f with
  | .produtorRural => !(t == .cooperativa && k.retornoBeneficiamento)
  | .transportador => !k.freteEmbutido
  | .residuos      => t != .comercial && k.coletorIncentivado && !k.bemVedado170
  | .usado         => t == .comercial

/-! ### Valor do crédito presumido -/

/-- Arts. 168 e 169: percentual sobre o valor líquido (`C = p * (P - C)`). Arts. 170 e 171:
percentual sobre o valor da aquisição. -/
def presumidoDe (f : Fonte) (valor p : Nat) : Nat :=
  match f with
  | .produtorRural | .transportador => presumidoLiquido valor p
  | .residuos | .usado => mulBps valor p

/-- Arts. 168, § 8º (ressarcimento permitido), 169, § 7º, 170, § 2º, e 171, § 2º (apenas dedução) -/
def ressarcivel : Fonte → Bool
  | .produtorRural => true
  | _              => false

/-- Percentual anulado em razão do destino (art. 51, caput e § 1º; exceção do § 2º, I; art. 52) -/
def anulBps (d : Destino) (sb : Nat) : Nat :=
  match d with
  | .exportacao => 0
  | .isenta     => 10000
  | .tributada | .aliqZero => min sb 10000

/-- Limite legal de ressarcimento: `rr` créditos ressarcíveis, `n` não ressarcíveis (só dedução),
`d` débitos. Os não ressarcíveis consomem os débitos primeiro. -/
def capRess (rr n d : Nat) : Nat := rr - (d - n)

def dCompra : Evento → Nat
  | .devolucaoCompra d => min d 10000
  | _ => 0

def dVenda : Evento → Nat
  | .devolucaoVenda d => min d 10000
  | _ => 0

def dPerda : Evento → Nat
  | .perda d => min d 10000
  | _ => 0

structure Cenario where
  tipo      : Tipo
  fonte     : Fonte
  cond      : Condicoes := {}
  valor     : Nat      -- valor pago ao fornecedor
  p         : Par      -- percentual do presumido no ano da aquisição
  pNovo     : Par      -- percentual do ano seguinte (art. 168, § 4º; art. 170, § 2º; art. 171, § 1º)
  insumoBps : Nat      -- insumos tributados adquiridos de terceiros (crédito financeiro), bps do valor
  margem    : Nat      -- margem de cada revenda (bps)
  destino   : Destino  -- destino da saída de E2
  sb        : Nat      -- parcela de saídas imunes/isentas de E2 (bps, art. 51, § 1º)
  evento    : Evento
  destino3  : Destino  -- destino da saída de E3
  deriving Repr

/-- Resultado de um tributo (centavos) -/
structure Fluxo where
  cp            : Nat  -- presumido apropriado, antes da anulação do art. 51
  cpNet         : Nat  -- presumido após anulação
  cfNet         : Nat  -- crédito financeiro (insumos de terceiros) após anulação
  vaza          : Nat  -- anulado + mantido ≠ apropriado (arredondamento)
  estorno       : Nat  -- estorno proporcional ao presumido apropriado
  estornoRecalc : Nat  -- estorno recalculado com o percentual do ano seguinte
  retidoRecalc  : Nat  -- presumido recalculado sobre o valor remanescente (percentual original)
  deb2          : Nat  -- débito de E2 após devolução de E3
  deb3          : Nat
  cr3           : Nat  -- crédito de E3 após anulação e devolução
  rrBase        : Nat  -- créditos ressarcíveis de E2 (período 1)
  nBase         : Nat  -- créditos só dedutíveis de E2 (período 1)
  r1Naive       : Nat  -- ressarcimento se o saldo credor fosse integralmente ressarcido
  r1Legal       : Nat  -- ressarcimento dentro do limite legal
  posterior     : Nat  -- ressarcido no período 1 sem lastro após o estorno do período 2
  deriving Repr

def fluxo (c : Cenario) (t : Tributo) : Fluxo :=
  let al := aliq t
  let elig := elegivel c.tipo c.fonte c.cond
  let cp := if elig then presumidoDe c.fonte c.valor (c.p.get t) else 0
  let cf := mulBps (mulBps c.valor c.insumoBps) al
  let an := anulBps c.destino c.sb
  let cpNet := mulBps cp (10000 - an)
  let cfNet := mulBps cf (10000 - an)
  let vaza := (cp - cpNet - mulBps cp an) + (cf - cfNet - mulBps cf an)
  let v2 := c.valor + mulBps c.valor c.margem
  let deb := if c.destino == .tributada then mulBps v2 al else 0
  let dC := dCompra c.evento
  let dEv := dC + dPerda c.evento
  let estorno := mulBps cpNet dEv
  let estornoRecalc :=
    if dC > 0 && elig then
      mulBps (presumidoDe c.fonte (mulBps c.valor dC) (c.pNovo.get t)) (10000 - an)
    else estorno
  let retidoRecalc :=
    if elig then
      mulBps (presumidoDe c.fonte (c.valor - mulBps c.valor dEv) (c.p.get t)) (10000 - an)
    else 0
  let deb2 := deb - mulBps deb (dVenda c.evento)
  let ress := ressarcivel c.fonte
  let rrBase := cfNet + (if ress then cpNet else 0)
  let nBase := if ress then 0 else cpNet
  let r1Naive := (rrBase + nBase) - deb
  let r1Legal := capRess rrBase nBase deb
  let rrE := if ress then estorno else 0
  let nE := estorno - rrE
  let cap2 := capRess (rrBase - rrE) (nBase - nE) deb2
  let existeE3 := c.destino == .tributada || c.destino == .aliqZero
  let cr3Brut := if c.destino == .tributada then deb else 0
  let cr3Net := mulBps cr3Brut (10000 - anulBps c.destino3 0)
  let cr3 := cr3Net - mulBps cr3Net (dVenda c.evento)
  let v3 := v2 + mulBps v2 c.margem
  let deb3 := if existeE3 && c.destino3 == .tributada then mulBps v3 al else 0
  { cp, cpNet, cfNet, vaza, estorno, estornoRecalc, retidoRecalc, deb2, deb3, cr3
    rrBase, nBase, r1Naive, r1Legal, posterior := r1Legal - cap2 }

/-! ### Teoremas -/

theorem mulBps_le (x b : Nat) (h : b ≤ 10000) : mulBps x b ≤ x := by
  unfold mulBps
  exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm 10000]; exact Nat.mul_le_mul_left _ h)

/-- O limite legal nunca excede o ressarcimento do saldo credor integral -/
theorem capRess_le_naive (rr n d : Nat) : capRess rr n d ≤ (rr + n) - d := by
  unfold capRess; omega

/-- O limite legal nunca excede os créditos ressarcíveis (arts. 169, § 7º; 170, § 2º; 171, § 2º) -/
theorem capRess_le_rr (rr n d : Nat) : capRess rr n d ≤ rr := by
  unfold capRess; omega

/-- Se os débitos absorvem os créditos não ressarcíveis, ressarcir o saldo inteiro é legal -/
theorem capRess_eq_naive (rr n d : Nat) (h : n ≤ d) : capRess rr n d = (rr + n) - d := by
  unfold capRess; omega

/-- Caso contrário, o excesso de ressarcimento é exatamente `n - d` (quando há saldo) -/
theorem excesso_ressarcimento (rr n d : Nat) (h : d ≤ n) :
    ((rr + n) - d) - capRess rr n d = n - d := by
  unfold capRess; omega

/-- Presumido de fonte não ressarcível: o ressarcimento legal é limitado ao crédito financeiro -/
theorem ressarcimento_fonte_nao_ressarcivel (cf cp d : Nat) : capRess cf cp d ≤ cf :=
  capRess_le_rr cf cp d

theorem anulBps_le (d : Destino) (sb : Nat) : anulBps d sb ≤ 10000 := by
  cases d <;> simp [anulBps] <;> omega

theorem anulBps_exportacao (sb : Nat) : anulBps .exportacao sb = 0 := rfl

theorem anulBps_isenta (sb : Nat) : anulBps .isenta sb = 10000 := rfl

/-- O estorno proporcional nunca excede o crédito apropriado -/
theorem estorno_proporcional_le (cp d : Nat) (h : d ≤ 10000) : mulBps cp d ≤ cp :=
  mulBps_le cp d h

theorem dCompra_le (e : Evento) : dCompra e ≤ 10000 := by
  cases e <;> simp [dCompra] <;> omega

/-- A anulação do art. 51 nunca cria crédito -/
theorem anulacao_nao_cria_credito (cp d sb : Nat) (_ : d = anulBps .tributada sb) :
    mulBps cp (10000 - d) ≤ cp :=
  mulBps_le cp _ (Nat.sub_le _ _)

/-- Coerência com `NaoCumulatividade.presumidoRessarcivel` (art. 168, § 8º; art. 169, § 7º) -/
theorem ressarcivel_coerente_rural :
    presumidoRessarcivel .produtorRuralPF = ressarcivel .produtorRural := by decide

theorem ressarcivel_coerente_transportador :
    presumidoRessarcivel .transportadorAutonomoPF = ressarcivel .transportador := by decide

/-- Ressarcimento vedado nos arts. 169, 170 e 171 -/
theorem ressarcimento_vedado :
    ressarcivel .transportador = false ∧ ressarcivel .residuos = false
      ∧ ressarcivel .usado = false := by decide

theorem presumido_rural_eh_liquido (v p : Nat) :
    presumidoDe .produtorRural v p = presumidoLiquido v p := rfl

/-- Art. 170: o revendedor puro não realiza destinação final; art. 171: só o revendedor adquire
bem usado para revenda -/
theorem comercial_sem_residuos : elegivel .comercial .residuos {} = false := by decide

theorem agroindustria_sem_usado : elegivel .agroindustria .usado {} = false := by decide

theorem cooperativa_beneficiamento_sem_presumido :
    elegivel .cooperativa .produtorRural { retornoBeneficiamento := true } = false := by decide

/-! ### Elegibilidade por tipo -/

def condVariantes : List (String × Condicoes) :=
  [("base", {}), ("retornoBeneficiamento", { retornoBeneficiamento := true }),
   ("freteEmbutido", { freteEmbutido := true }),
   ("semColetorIncentivado", { coletorIncentivado := false }),
   ("bemVedado170", { bemVedado170 := true })]

def todasFontes : List Fonte := [.produtorRural, .transportador, .residuos, .usado]

def todosTipos : List Tipo := [.comercial, .agroindustria, .cooperativa]

#eval show IO Unit from do
  IO.println "Matriz de elegibilidade (comercial, agroindustria, cooperativa):"
  for f in todasFontes do
    for (nome, k) in condVariantes do
      let l := todosTipos.map fun t => elegivel t f k
      IO.println s!"  {repr f} / {nome}: {l}"

/-! ### Busca combinatória: cadeia E1 → E2 → E3 -/

def pares : Fonte → List (Par × Par)
  | .produtorRural | .transportador =>
      [(⟨300, 200⟩, ⟨300, 200⟩), (⟨300, 200⟩, ⟨500, 350⟩)]
  | .residuos => [(⟨130, 700⟩, ⟨260, 700⟩), (⟨520, 700⟩, ⟨1300, 700⟩)] -- 2029→2030 e 2032→2033
  | .usado    => [(⟨1770, 880⟩, ⟨1770, 880⟩), (⟨1770, 880⟩, ⟨1800, 880⟩)]

def eventos : List Evento :=
  [.nenhum, .devolucaoCompra 2500, .devolucaoCompra 10000, .devolucaoVenda 5000,
   .perda 3333, .perda 10000]

structure Flags where
  excesso      : Nat   -- ressarcimento acima do limite legal (se o saldo fosse ressarcido integralmente)
  posterior    : Nat   -- ressarcimento legal do período 1 sem lastro após o estorno
  recalcDif    : Nat   -- |estorno recalculado - estorno proporcional ao apropriado|
  recalcExcede : Bool  -- estorno recalculado maior que o presumido apropriado
  vaza         : Nat
  retidoDif    : Nat   -- |presumido retido - presumido recalculado sobre o remanescente|
  cadeiaViol   : Bool  -- crédito de E3 > débito de E2, ou a cadeia paga mais que os créditos externos
  legalInvalido: Bool  -- ressarcimento legal acima dos créditos ressarcíveis
  deriving Repr

def flagsDe (a b : Fluxo) : Flags :=
  let viola (k : Fluxo) : Bool :=
    let cred2 : Int := Int.ofNat (k.cpNet + k.cfNet - k.estorno)
    let rev : Int := Int.ofNat (k.deb2 + k.deb3) - cred2 - Int.ofNat k.cr3
    k.cr3 > k.deb2 || rev < -cred2
  { excesso := (a.r1Naive - a.r1Legal) + (b.r1Naive - b.r1Legal)
    posterior := a.posterior + b.posterior
    recalcDif := absDif a.estornoRecalc a.estorno + absDif b.estornoRecalc b.estorno
    recalcExcede := a.estornoRecalc > a.cpNet || b.estornoRecalc > b.cpNet
    vaza := a.vaza + b.vaza
    retidoDif := absDif (a.cpNet - a.estorno) a.retidoRecalc
                  + absDif (b.cpNet - b.estorno) b.retidoRecalc
    cadeiaViol := viola a || viola b
    legalInvalido := a.r1Legal > a.rrBase || b.r1Legal > b.rrBase }

structure Relatorio where
  total          : Nat
  excesso        : Nat  -- cenários com ressarcimento do saldo inteiro acima do limite
  excRural       : Nat
  excTransp      : Nat
  excResiduos    : Nat
  excUsado       : Nat
  excComercial   : Nat
  excAgro        : Nat
  excCoop        : Nat
  maxExcesso     : Nat
  posterior      : Nat  -- ressarcimento legal sem lastro após estorno posterior
  maxPosterior   : Nat
  recalcDiverge  : Nat  -- estorno recalculado ≠ proporcional ao apropriado
  maxRecalcDif   : Nat
  recalcExcede   : Nat
  recalcMesmoPct : Nat  -- divergência só por arredondamento (percentual inalterado)
  maxRecalcMesmo : Nat
  recalcMudaPct  : Nat  -- divergência com mudança do percentual anual
  maxRecalcMuda  : Nat
  excedeMudaPct  : Nat  -- estorno recalculado > apropriado, com mudança do percentual
  vaza           : Nat  -- anulação do art. 51 com resíduo de arredondamento
  maxVaza        : Nat
  retidoDiverge  : Nat
  maxRetidoDif   : Nat
  cadeiaViol     : Nat
  legalInvalido  : Nat
  assimTipo      : Nat  -- mesmo cenário, presumido distinto conforme o tipo de adquirente
  assimRessTipo  : Nat  -- mesmo cenário, ressarcimento legal distinto conforme o tipo
  exemplos       : List String
  deriving Repr

def addEx (r : Relatorio) (tag : String) (s : String) : Relatorio :=
  if r.exemplos.any (·.startsWith tag) then r else { r with exemplos := r.exemplos ++ [s!"{tag}: {s}"] }

def busca : Relatorio := Id.run do
  let mut r : Relatorio :=
    { total := 0
      excesso := 0
      excRural := 0
      excTransp := 0
      excResiduos := 0
      excUsado := 0
      excComercial := 0
      excAgro := 0
      excCoop := 0
      maxExcesso := 0
      posterior := 0
      maxPosterior := 0
      recalcDiverge := 0
      maxRecalcDif := 0
      recalcExcede := 0
      recalcMesmoPct := 0
      maxRecalcMesmo := 0
      recalcMudaPct := 0
      maxRecalcMuda := 0
      excedeMudaPct := 0
      vaza := 0
      maxVaza := 0
      retidoDiverge := 0
      maxRetidoDif := 0
      cadeiaViol := 0
      legalInvalido := 0
      assimTipo := 0
      assimRessTipo := 0
      exemplos := [] }
  for f in todasFontes do
   for (p, pNovo) in pares f do
    for valor in [99, 12345, 99999] do
     for ins in [0, 5000] do
      for margem in [0, 2000] do
       for dest in [Destino.tributada, .exportacao, .aliqZero, .isenta] do
        for sb in [0, 3333] do
         for ev in eventos do
          for d3 in [Destino.tributada, .aliqZero, .exportacao, .isenta] do
           let mut cps : List Nat := []
           let mut ress : List Nat := []
           for tp in todosTipos do
            let c : Cenario := { tipo := tp, fonte := f, valor, p, pNovo, insumoBps := ins
                                 margem, destino := dest, sb, evento := ev, destino3 := d3 }
            let a := fluxo c .ibs
            let b := fluxo c .cbs
            let k := flagsDe a b
            cps := cps ++ [a.cpNet]
            ress := ress ++ [a.r1Legal + b.r1Legal]
            r := { r with total := r.total + 1 }
            if k.excesso > 0 then
              r := { r with excesso := r.excesso + 1
                            excRural := r.excRural + (if f == .produtorRural then 1 else 0)
                            excTransp := r.excTransp + (if f == .transportador then 1 else 0)
                            excResiduos := r.excResiduos + (if f == .residuos then 1 else 0)
                            excUsado := r.excUsado + (if f == .usado then 1 else 0)
                            excComercial := r.excComercial + (if tp == .comercial then 1 else 0)
                            excAgro := r.excAgro + (if tp == .agroindustria then 1 else 0)
                            excCoop := r.excCoop + (if tp == .cooperativa then 1 else 0)
                            maxExcesso := Nat.max r.maxExcesso k.excesso }
              r := addEx r "excesso" s!"{repr c} => naive={a.r1Naive}/{b.r1Naive} legal={a.r1Legal}/{b.r1Legal}"
            if k.posterior > 0 then
              r := { r with posterior := r.posterior + 1
                            maxPosterior := Nat.max r.maxPosterior k.posterior }
              r := addEx r "posterior" s!"{repr c} => {k.posterior}"
            if k.recalcDif > 0 then
              r := { r with recalcDiverge := r.recalcDiverge + 1
                            maxRecalcDif := Nat.max r.maxRecalcDif k.recalcDif }
              r := addEx r "recalc" s!"{repr c} => estorno={a.estorno}/{b.estorno} recalc={a.estornoRecalc}/{b.estornoRecalc}"
            if k.recalcDif > 0 then
              if pNovo == p then
                r := { r with recalcMesmoPct := r.recalcMesmoPct + 1
                              maxRecalcMesmo := Nat.max r.maxRecalcMesmo k.recalcDif }
              else
                r := { r with recalcMudaPct := r.recalcMudaPct + 1
                              maxRecalcMuda := Nat.max r.maxRecalcMuda k.recalcDif }
            if k.recalcExcede && pNovo != p then
              r := { r with excedeMudaPct := r.excedeMudaPct + 1 }
            if k.recalcExcede then
              r := { r with recalcExcede := r.recalcExcede + 1 }
              r := addEx r "recalcExcede" s!"{repr c} => cpNet={a.cpNet}/{b.cpNet} recalc={a.estornoRecalc}/{b.estornoRecalc}"
            if k.vaza > 0 then
              r := { r with vaza := r.vaza + 1, maxVaza := Nat.max r.maxVaza k.vaza }
              r := addEx r "vaza" s!"{repr c} => {k.vaza}"
            if k.retidoDif > 0 then
              r := { r with retidoDiverge := r.retidoDiverge + 1
                            maxRetidoDif := Nat.max r.maxRetidoDif k.retidoDif }
              r := addEx r "retido" s!"{repr c} => retido={a.cpNet - a.estorno} recalc={a.retidoRecalc}"
            if k.cadeiaViol then
              r := { r with cadeiaViol := r.cadeiaViol + 1 }
              r := addEx r "cadeia" s!"{repr c}"
            if k.legalInvalido then
              r := { r with legalInvalido := r.legalInvalido + 1 }
              r := addEx r "legalInvalido" s!"{repr c}"
           if cps.any (· != cps.head!) then
             r := { r with assimTipo := r.assimTipo + 1 }
             r := addEx r "assimTipo" s!"fonte={repr f} valor={valor} dest={repr dest} cpNet(ibs)={cps}"
           if ress.any (· != ress.head!) then
             r := { r with assimRessTipo := r.assimRessTipo + 1 }
             r := addEx r "assimRess" s!"fonte={repr f} valor={valor} dest={repr dest} ins={ins} ev={repr ev} ressLegal={ress}"
  return r

#eval busca

end BrTaxChecks.CreditoPresumido
