import BrTaxChecks.NaoCumulatividade

namespace BrTaxChecks.SplitPayment

open BrTaxChecks.NaoCumulatividade

/-!
Extinção dos débitos de IBS e CBS e split payment (LC 214/2025, arts. 27 a 35 e art. 53).

Mapeamento dos artigos no texto do corpus (`lcp214_split_payment.txt`):
- art. 27: modalidades de extinção; parágrafo único: imputação (cronológica ou vinculada à operação);
- art. 31: split payment; art. 32: procedimento padrão; art. 33: procedimento simplificado;
- art. 34: regras (parcelas proporcionais, antecipação de recebíveis, saldo a recolher);
- art. 36 (citado no art. 27, IV): recolhimento pelo adquirente;
- art. 53: ordem de utilização dos créditos.

O modelo trata um único tributo (alíquota total de 26,50% em basis points) e um único fornecedor.
Valores em centavos. A divisão é inteira e truncada, como em `NaoCumulatividade`.
-/

/-! ### Modalidades de extinção (art. 27) -/

inductive Modalidade where
  | compensacao        -- inciso I (arts. 47 a 56; art. 53)
  | pagamento          -- inciso II
  | splitPadrao        -- inciso III, procedimento padrão (art. 32)
  | splitSimplificado  -- inciso III, procedimento simplificado (art. 33)
  | adquirente         -- inciso IV (art. 36)
  | responsavel        -- inciso V
  deriving DecidableEq, Repr

inductive Imputacao where
  | cronologica        -- parágrafo único, I: ordem cronológica do documento fiscal
  | vinculadaOperacao  -- parágrafo único, II e III: vinculada à operação
  deriving DecidableEq, Repr

/-- Parágrafo único do art. 27. No inciso V, `especifica` indica se o responsável paga uma operação
específica (III). -/
def imputacao (m : Modalidade) (especifica : Bool := true) : Imputacao :=
  match m with
  | .compensacao | .pagamento => .cronologica
  | .splitPadrao | .splitSimplificado | .adquirente => .vinculadaOperacao
  | .responsavel => if especifica then .vinculadaOperacao else .cronologica

/-- Art. 33, § 7º, II: o simplificado não gera crédito ao adquirente regular. Nas demais modalidades
o crédito acompanha a extinção (art. 47, caput; Decreto 12.955, art. 26, § 4º, II). -/
def geraCreditoAdquirente : Modalidade → Bool
  | .splitSimplificado => false
  | _ => true

/-! ### Retenção por operação -/

def debitoDe (valor aliqBps : Nat) : Nat := valor * aliqBps / 10000

/-- Art. 32, § 3º: a retenção é a diferença positiva entre o débito destacado e o já extinto.
Com parcelas (art. 34, II), cada parcela retém no máximo a sua parte proporcional. -/
def retencaoPadrao (debito extinto parte : Nat) : Nat := min parte (debito - extinto)

/-- Art. 33, § 1º: percentual preestabelecido do valor, sem relação com o débito (§ 2º, III). -/
def retencaoSimplificada (valorParcela pctBps : Nat) : Nat := valorParcela * pctBps / 10000

/-- `n` parcelas iguais; a última absorve o resto do valor. -/
def parcelas (valor n : Nat) : List Nat :=
  if n = 0 then [] else List.replicate (n - 1) (valor / n) ++ [valor - (n - 1) * (valor / n)]

def soma (l : List Nat) : Nat := l.foldl (· + ·) 0

/-- Distribui `total` proporcionalmente aos `pesos` (art. 34, II). Sem `fechaResto`, cada parte é
truncada; com `fechaResto`, a última parcela absorve a diferença. -/
def distribuir (total : Nat) (pesos : List Nat) (fechaResto : Bool) : List Nat :=
  let s := soma pesos
  if s = 0 then pesos.map (fun _ => 0) else
  let base := pesos.map (fun p => total * p / s)
  if fechaResto then
    match base.reverse with
    | [] => []
    | _ :: resto => resto.reverse ++ [total - soma resto]
  else base

/-- Retém parcelas sucessivas no procedimento padrão. Devolve (extinto final, total retido). -/
def retemSequencia (debito extinto0 : Nat) (partes : List Nat) : Nat × Nat :=
  partes.foldl (fun (acc : Nat × Nat) p =>
    let r := retencaoPadrao debito acc.1 p
    (acc.1 + r, acc.2 + r)) (extinto0, 0)

/-- Art. 53, II: os créditos abatem primeiro os débitos de documentos anteriores (`outros`) e depois
o débito da operação. Devolve (compensado na operação, crédito restante). -/
def compensaPeriodo (credito outros debitoOp : Nat) : Nat × Nat :=
  let disp := credito - min credito outros
  let c := min disp debitoOp
  (c, disp - c)

/-! ### Cenário de uma operação com liquidação parcelada -/

structure Cenario where
  valor         : Nat
  aliqBps       : Nat := 2650
  n             : Nat          -- número de parcelas
  k             : Nat          -- parcelas liquidadas antes do fechamento do período de apuração
  modal         : Modalidade
  credito       : Nat          -- saldo credor disponível (art. 53)
  outros        : Nat          -- débitos não extintos de documentos anteriores
  splitPrimeiro : Bool         -- simplificado antes da compensação (art. 33, § 3º, II x art. 53, II)
  fechaResto    : Bool         -- última parcela absorve o resíduo do arredondamento
  pctSimpBps    : Nat := 0
  deriving Repr

structure Resultado where
  debito        : Nat
  retidoPeriodo : Nat  -- retido de parcelas liquidadas até o fechamento
  compensado    : Nat  -- art. 53, II
  retidoPos     : Nat  -- retido de parcelas liquidadas depois do fechamento
  devolvido     : Nat  -- simplificado: retenção sobrante devolvida em 3 dias úteis (art. 33, § 4º)
  saldoAPagar   : Nat  -- débito restante pago pelo contribuinte (art. 29 e art. 34, IV)
  creditoFinal  : Nat
  deriving Repr

def avaliar (c : Cenario) : Resultado :=
  let d := debitoDe c.valor c.aliqBps
  let vs := parcelas c.valor c.n
  let partes := distribuir d vs c.fechaResto
  let (comp0, cred0) := compensaPeriodo c.credito c.outros d
  match c.modal with
  | .compensacao | .pagamento | .responsavel =>
      { debito := d, retidoPeriodo := 0, compensado := comp0, retidoPos := 0, devolvido := 0
        saldoAPagar := d - comp0 + (c.outros - min c.credito c.outros), creditoFinal := cred0 }
  | .adquirente =>
      -- o adquirente recolhe o débito vinculado à operação antes do fechamento (art. 27, IV)
      { debito := d, retidoPeriodo := d, compensado := 0, retidoPos := 0, devolvido := 0
        saldoAPagar := c.outros - min c.credito c.outros
        creditoFinal := c.credito - min c.credito c.outros }
  | .splitPadrao =>
      let (ext1, ret1) := retemSequencia d 0 (partes.take c.k)
      let (comp, cred) := compensaPeriodo c.credito c.outros (d - ext1)
      let (ext2, ret2) := retemSequencia d (ext1 + comp) (partes.drop c.k)
      { debito := d, retidoPeriodo := ret1, compensado := comp, retidoPos := ret2, devolvido := 0
        saldoAPagar := d - ext2 + (c.outros - min c.credito c.outros), creditoFinal := cred }
  | .splitSimplificado =>
      let pool := soma ((vs.take c.k).map (retencaoSimplificada · c.pctSimpBps))
      let total := c.outros + d
      if c.splitPrimeiro then
        let u := min pool total
        let comp := min c.credito (total - u)
        -- a parte da operação é o que sobra após os débitos anteriores
        let compOp := comp - min comp (c.outros - min c.outros u)
        { debito := d, retidoPeriodo := u, compensado := compOp, retidoPos := 0
          devolvido := pool - u, saldoAPagar := total - u - comp, creditoFinal := c.credito - comp }
      else
        let comp := min c.credito total
        let u := min pool (total - comp)
        let compOp := comp - min comp c.outros
        { debito := d, retidoPeriodo := u, compensado := compOp, retidoPos := 0
          devolvido := pool - u, saldoAPagar := total - comp - u, creditoFinal := c.credito - comp }

/-- Caixa que sai do fornecedor para extinguir `outros` e o débito da operação: retenção efetivamente
usada mais o saldo pago. No simplificado, `retidoPeriodo` já é líquido da devolução. -/
def caixaFornecedor (r : Resultado) : Nat := r.retidoPeriodo + r.retidoPos + r.saldoAPagar

/-- Caixa de referência: só compensação (art. 53) e pagamento do saldo. -/
def caixaReferencia (c : Cenario) : Nat :=
  let d := debitoDe c.valor c.aliqBps
  d + c.outros - min c.credito (c.outros + d)

/-! ### Devolução após a retenção (art. 47, §§ 8º e 12 c/c art. 34, II) -/

structure ResDevolucao where
  debitoApos : Nat  -- débito remanescente após o estorno proporcional
  retido     : Nat  -- retido até a devolução
  excesso    : Nat  -- retido acima do débito remanescente
  falta      : Nat  -- débito remanescente sem retenção após as parcelas restantes
  deriving Repr

def avaliarDevolucao (valor aliqBps n k dBps : Nat) (fechaResto : Bool) : ResDevolucao :=
  let d := debitoDe valor aliqBps
  let vs := parcelas valor n
  let partes := distribuir d vs fechaResto
  let (ext, ret) := retemSequencia d 0 (partes.take k)
  let est := devolucaoProporcional d dBps 10000
  let d' := d - est
  let exc := ext - min ext d'
  -- parcelas restantes reduzidas pelo mesmo percentual
  let resto := (vs.drop k).map (fun v => v - devolucaoProporcional v dBps 10000)
  let futuro := distribuir (d' - min ext d') resto fechaResto
  let (extFim, _) := retemSequencia d' (min ext d') futuro
  { debitoApos := d', retido := ret, excesso := exc, falta := d' - extFim }

/-! ### Invariantes -/

/-- A retenção do procedimento padrão nunca excede o débito ainda não extinto (art. 32, § 3º). -/
theorem retencaoPadrao_le (debito extinto parte : Nat) :
    retencaoPadrao debito extinto parte ≤ debito - extinto := by
  unfold retencaoPadrao
  exact Nat.min_le_right _ _

/-- Se o extinto não excede o débito, após a retenção ainda não excede. -/
theorem retencaoPadrao_conserva (debito extinto parte : Nat) (h : extinto ≤ debito) :
    extinto + retencaoPadrao debito extinto parte ≤ debito := by
  unfold retencaoPadrao
  have := Nat.min_le_right parte (debito - extinto)
  omega

/-- A retenção de uma parcela não excede a parte proporcional. -/
theorem retencaoPadrao_le_parte (debito extinto parte : Nat) :
    retencaoPadrao debito extinto parte ≤ parte := by
  unfold retencaoPadrao
  exact Nat.min_le_left _ _

/-- Art. 33, § 7º, II: o simplificado nunca gera crédito ao adquirente. -/
theorem simplificado_sem_credito : geraCreditoAdquirente .splitSimplificado = false := rfl

/-- Cruzamento com `NaoCumulatividade`: um adquirente regular cujo débito não é tido como extinto
(`debitoExtinto = false`, como no simplificado) não apropria crédito de fornecedor regular. -/
theorem sem_extincao_sem_credito (op : Operacao) (hf : op.regimeFornecedor = .regular)
    (he : op.debitoExtinto = false) (hc : op.combustivelEspecifico = false)
    (hi : op.extincaoImplementada = true) :
    creditoApropriavel op = 0 := by
  have hr : requisitoExtincao op = false := by
    simp [requisitoExtincao, he, hc, hi]
  simp [creditoApropriavel, creditoBruto, hf, hr]

/-- Imputação: o split é sempre vinculado à operação; a compensação e o pagamento são cronológicos. -/
theorem split_vinculado (m : Modalidade) (h : m = .splitPadrao ∨ m = .splitSimplificado) :
    imputacao m = .vinculadaOperacao := by
  rcases h with h | h <;> simp [imputacao, h]

/-! ### Busca combinatória -/

structure Relatorio where
  total             : Nat
  retencaoExcede    : Nat  -- retenção total > débito (padrão)
  residuoParcelas   : Nat  -- padrão sem fechaResto: débito não retido por truncamento (sem crédito)
  maxResiduo        : Nat
  caixaPreso        : Nat  -- caixa do fornecedor > referência, com saldo credor disponível
  maxCaixaPreso     : Nat
  mesmoCenarioK     : Nat  -- pares (k, k') do mesmo cenário com caixa diferente apenas pelo momento
  ordemDivergePool  : Nat  -- simplificado: ordem split/compensação altera o crédito final
  maxDifOrdem       : Nat
  simplSubRetencao  : Nat  -- simplificado com retenção < débito
  simplSobreRetencao: Nat  -- simplificado com retenção > débito
  credBoolPerde     : Nat  -- crédito booleano (art. 47) < retenção por resíduo de arredondamento
  maxCredBoolPerde  : Nat
  deriving Repr

def valoresBusca : List Nat := [1, 99, 10000, 12345, 99999]
def parcelasBusca : List Nat := [1, 2, 3, 6, 12]

def buscaSplit : Relatorio := Id.run do
  let mut r : Relatorio := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  for v in valoresBusca do
   for n in parcelasBusca do
    for fr in [false, true] do
     for modal in [Modalidade.compensacao, .splitPadrao, .splitSimplificado, .adquirente] do
      for kk in [0, 1, n / 2, n] do
       let d := debitoDe v 2650
       for cr in [0, d / 2, d, 3 * d] do
        for out in [0, d] do
         for sp in [false, true] do
          for pct in [0, 500, 1000, 2650, 4000] do
           if modal != .splitSimplificado && pct != 0 then continue
           if modal != .splitSimplificado && sp then continue
           let c : Cenario := { valor := v, n := n, k := kk, modal := modal, credito := cr
                                outros := out, splitPrimeiro := sp, fechaResto := fr, pctSimpBps := pct }
           let x := avaliar c
           r := { r with total := r.total + 1 }
           if modal == .splitPadrao && x.retidoPeriodo + x.retidoPos > d then
             r := { r with retencaoExcede := r.retencaoExcede + 1 }
           if modal == .splitPadrao && cr == 0 && out == 0 && kk == n && !fr && x.saldoAPagar > 0 then
             r := { r with residuoParcelas := r.residuoParcelas + 1
                           maxResiduo := Nat.max r.maxResiduo x.saldoAPagar }
           let ref := caixaReferencia c
           let cx := caixaFornecedor x
           if (modal == .splitPadrao || modal == .adquirente) && cr > 0 && cx > ref then
             r := { r with caixaPreso := r.caixaPreso + 1
                           maxCaixaPreso := Nat.max r.maxCaixaPreso (cx - ref) }
           if modal == .splitSimplificado then
             let pool := soma (((parcelas v n).take kk).map (retencaoSimplificada · pct))
             if kk == n && pct > 0 && sp && cr == 0 && out == 0 then
               if pool < d then r := { r with simplSubRetencao := r.simplSubRetencao + 1 }
               if pool > d then r := { r with simplSobreRetencao := r.simplSobreRetencao + 1 }
             if sp then
               let y := avaliar { c with splitPrimeiro := false }
               if x.creditoFinal != y.creditoFinal then
                 let dif := Int.natAbs ((x.creditoFinal : Int) - y.creditoFinal)
                 r := { r with ordemDivergePool := r.ordemDivergePool + 1
                               maxDifOrdem := Nat.max r.maxDifOrdem dif }
           -- momento da liquidação: mesmo cenário, k = 0 versus k = n
           if modal == .splitPadrao && kk == 0 && n > 1 then
             let a := caixaFornecedor (avaliar c)
             let b := caixaFornecedor (avaliar { c with k := n })
             if a != b then r := { r with mesmoCenarioK := r.mesmoCenarioK + 1 }
           -- crédito do adquirente: extinção booleana (art. 47, caput) versus retenção proporcional
           if modal == .splitPadrao && cr == 0 && out == 0 && kk == n then
             let op : Operacao :=
               { valorCentavos := v, aliquotaBps := 2650, regimeFornecedor := .regular
                 regimeAdquirente := .regular, destinacao := .insumoOuRevenda
                 debitoExtinto := x.saldoAPagar == 0, credPresumidoBps := 0 }
             let cb := creditoApropriavel op
             let prop := x.retidoPeriodo + x.retidoPos
             if cb < prop then
               r := { r with credBoolPerde := r.credBoolPerde + 1
                             maxCredBoolPerde := Nat.max r.maxCredBoolPerde (prop - cb) }
  return r

#eval buscaSplit

structure RelDev where
  total       : Nat
  comExcesso  : Nat
  maxExcesso  : Nat
  comFalta    : Nat
  maxFalta    : Nat
  deriving Repr

def buscaDevolucao : RelDev := Id.run do
  let mut r : RelDev := ⟨0, 0, 0, 0, 0⟩
  for v in valoresBusca do
   for n in parcelasBusca do
    for fr in [false, true] do
     for kk in [0, 1, n / 2, n] do
      for dv in [0, 1000, 2500, 3333, 5000, 10000] do
        let x := avaliarDevolucao v 2650 n kk dv fr
        r := { r with total := r.total + 1 }
        if x.excesso > 0 then
          r := { r with comExcesso := r.comExcesso + 1, maxExcesso := Nat.max r.maxExcesso x.excesso }
        if x.falta > 0 then
          r := { r with comFalta := r.comFalta + 1, maxFalta := Nat.max r.maxFalta x.falta }
  return r

#eval buscaDevolucao

/-- Pagamento parcial (art. 31, § 1º-A, II): a mesma parcela quitada em `m` pagamentos de mesmo valor.
Devolve o débito da parcela que deixa de ser retido por truncamento. -/
def residuoPagamentoParcial (valorParcela debitoParcela m : Nat) : Nat :=
  if m = 0 then 0 else
  let pagos := parcelas valorParcela m
  let ret := soma ((distribuir debitoParcela pagos false))
  debitoParcela - ret

def buscaParcial : Nat × Nat × Nat := Id.run do
  let mut total := 0
  let mut comResiduo := 0
  let mut maxRes := 0
  for v in [1, 99, 10000, 12345, 99999] do
   for m in [1, 2, 3, 7, 10] do
     let d := debitoDe v 2650
     let res := residuoPagamentoParcial v d m
     total := total + 1
     if res > 0 then comResiduo := comResiduo + 1
     maxRes := Nat.max maxRes res
  return (total, comResiduo, maxRes)

#eval buscaParcial

end BrTaxChecks.SplitPayment
