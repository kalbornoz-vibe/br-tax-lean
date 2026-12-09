import BrTaxChecks.NaoCumulatividade

namespace BrTaxChecks.BensImoveis

open BrTaxChecks.NaoCumulatividade

/-!
Operações com bens imóveis (LC 214/2025, arts. 251 a 270, com a redação da LC 227/2026, e
Decreto 12.955/2026, arts. 359 a 386 e 461 a 463).

Convenções: valores em centavos; alíquotas em basis points (2650 = 26,50%). A subtração em `Nat`
é truncada em zero, o que implementa o piso zero da base de cálculo (art. 259, "até o limite do
valor da base de cálculo").
-/

/-! ### 1. Base de cálculo: redutor de ajuste (arts. 257/258) e redutor social (arts. 259/260) -/

/-- Redutor social na alienação de imóvel residencial novo: R$ 100.000,00 (art. 259) -/
def socialResidencialNovo : Nat := 10000000
/-- Redutor social na alienação de lote residencial: R$ 30.000,00 (art. 259) -/
def socialLote : Nat := 3000000
/-- Redutor social na locação residencial: R$ 600,00 por mês e por imóvel (art. 260) -/
def socialLocacaoMes : Nat := 60000
/-- Alíquota de referência utilizada nas simulações (26,50%) -/
def aliqRef : Nat := 2650

inductive TipoImovel where
  | residencialNovo
  | loteResidencial
  | outro              -- usado, comercial, rural etc.: sem redutor social
  deriving DecidableEq, Repr

inductive Adquirente where
  | regular
  | naoContribuinte
  deriving DecidableEq, Repr

structure Alienacao where
  valor         : Nat
  ajuste        : Nat   -- redutor de ajuste vinculado ao imóvel, já corrigido (art. 257, § 3º)
  tipo          : TipoImovel
  socialJaUsado : Bool := false   -- art. 259, § 2º: uma única vez por imóvel
  adquirente    : Adquirente := .naoContribuinte
  aliqBps       : Nat := aliqRef
  deriving DecidableEq, Repr

def socialDisponivel (t : TipoImovel) (usado : Bool) : Nat :=
  if usado then 0 else
    match t with
    | .residencialNovo => socialResidencialNovo
    | .loteResidencial => socialLote
    | .outro => 0

def dedAjuste (valor ajuste : Nat) : Nat := min ajuste valor

def baseAposAjuste (valor ajuste : Nat) : Nat := valor - dedAjuste valor ajuste

/-- O redutor social só incide sobre a base remanescente após o redutor de ajuste (art. 259) -/
def dedSocial (a : Alienacao) : Nat :=
  min (socialDisponivel a.tipo a.socialJaUsado) (baseAposAjuste a.valor a.ajuste)

def baseAlienacao (a : Alienacao) : Nat :=
  baseAposAjuste a.valor a.ajuste - dedSocial a

/-! ### 2. Alíquotas reduzidas (art. 261) -/

/-- Redução de 50% na alienação (art. 261, caput) -/
def aliqAlienacao (aliqBps : Nat) : Nat := aliqBps * 5000 / 10000
/-- Redução de 70% na locação, cessão onerosa e arrendamento (art. 261, parágrafo único).
Interpretação adotada: a redução específica de 70% substitui a de 50% (não são cumulativas). -/
def aliqLocacao (aliqBps : Nat) : Nat := aliqBps * 3000 / 10000
/-- Leitura alternativa (cumulativa) 50% e depois 70%: alíquota efetiva de 15% da cheia -/
def aliqLocacaoCumulativa (aliqBps : Nat) : Nat := aliqBps * 5000 / 10000 * 3000 / 10000

def tributoAlienacao (a : Alienacao) : Nat :=
  baseAlienacao a * aliqAlienacao a.aliqBps / 10000

/-- Redutor de ajuste que acompanha o imóvel na alienação (art. 257, § 4º):
mantido integralmente (mesmo valor) se o adquirente é regular; extinto nos demais casos. -/
def ajusteTransmitido (a : Alienacao) : Nat :=
  match a.adquirente with
  | .regular => a.ajuste
  | .naoContribuinte => 0

/-! ### 3. Créditos -/

inductive Origem where
  | contribuinteRegular
  | naoContribuinte
  | incorporacaoRET      -- opção irretratável do art. 485 da LC 214 (Dec. 12.955, art. 461)
  deriving DecidableEq, Repr

/-- Crédito do adquirente do imóvel: só o contribuinte regular que adquire de contribuinte regular
apropria o IBS/CBS da operação (art. 258, § 10); no RET não há crédito (Dec. art. 461, § 4º). -/
def creditoAquisicaoImovel (o : Origem) (adq : Adquirente) (tributoOp : Nat) : Nat :=
  match o, adq with
  | .contribuinteRegular, .regular => tributoOp
  | _, _ => 0

/-- Redutor de ajuste constituído para o adquirente -/
def ajusteConstituido (o : Origem) (adq : Adquirente) (ajusteVendedor valorAquisicao : Nat) : Nat :=
  match adq with
  | .naoContribuinte => 0
  | .regular =>
    match o with
    | .contribuinteRegular => ajusteVendedor  -- art. 257, § 4º, I e art. 258, § 10
    | .naoContribuinte => valorAquisicao      -- art. 258, III
    | .incorporacaoRET => valorAquisicao      -- Dec. art. 461, § 5º

/-- Crédito sobre insumos e serviços da obra (art. 262, § 2º), reaproveitando o módulo de
não cumulatividade: fornecedor e adquirente regulares, destinado à atividade tributada. -/
def creditoInsumoObra (valor : Nat) : Nat :=
  creditoApropriavel
    { valorCentavos := valor, aliquotaBps := aliqRef, regimeFornecedor := .regular
      regimeAdquirente := .regular, destinacao := .insumoOuRevenda, debitoExtinto := true
      credPresumidoBps := 0 }

/-- Bens e serviços adquiridos para contrapartidas urbanísticas que integram o redutor de ajuste
não geram crédito (art. 258, § 8º) -/
def creditoContrapartida (_valor : Nat) : Nat := 0

/-- Construção civil prestada a não contribuinte com fornecimento de materiais: o crédito dos
materiais fica limitado ao débito do serviço (art. 255, § 5º), salvo administração pública (§ 6º) -/
def creditoMateriaisConstrucao (creditoMateriais debitoServico : Nat) (adminPublica : Bool) : Nat :=
  if adminPublica then creditoMateriais else min creditoMateriais debitoServico

/-! ### Locação, cessão onerosa e arrendamento -/

structure Locacao where
  aluguelMes     : Nat   -- exclui tributos e condomínio (art. 255, § 2º)
  meses          : Nat
  residencialBps : Nat   -- fração de área residencial (Dec. art. 378)
  aliqBps        : Nat := aliqRef
  deriving Repr

def socialLocMes (l : Locacao) : Nat := socialLocacaoMes * l.residencialBps / 10000

def baseLocMes (l : Locacao) : Nat := l.aluguelMes - min l.aluguelMes (socialLocMes l)

def tributoLocacao (l : Locacao) : Nat :=
  l.meses * (baseLocMes l * aliqLocacao l.aliqBps / 10000)

/-- Pessoa física contribuinte por locação, no ano seguinte (art. 251, § 1º, I): as duas alíneas
são cumulativas (receita > R$ 240.000 e mais de 3 imóveis). -/
def pfLocacaoAnoSeguinte (receita nImoveis : Nat) : Bool :=
  receita > 24000000 && nImoveis > 3

/-- Pessoa física contribuinte no próprio ano (art. 251, § 2º, II), na leitura literal: basta
exceder em 20% o limite da alínea "a", sem exigir mais de 3 imóveis. -/
def pfLocacaoNoAno (receita : Nat) : Bool :=
  receita > 24000000 * 12 / 10

/-! ### Permuta (art. 252, §§ 2º, 3º, 5º e 5º-A) -/

/-- Tratamento da torna recebida pelo contribuinte regular que permuta com não contribuinte:
- `literal`: a torna reduz o ajuste (§ 5º-A, II, "c") e abate-se do ajuste na base da torna;
- `semDeducao`: a torna é tributada integralmente e, além disso, o ajuste é reduzido;
- `proporcional`: apenas a fração do imóvel correspondente à torna consome o ajuste. -/
inductive ModoTorna where
  | literal
  | semDeducao
  | proporcional
  deriving DecidableEq, Repr

structure Permuta where
  valorDado   : Nat   -- valor do imóvel entregue pelo contribuinte regular
  ajusteDado  : Nat   -- redutor de ajuste do imóvel entregue
  tornaPagaRegular : Nat  -- torna paga pelo contribuinte regular
  tornaPagaNC : Nat   -- torna paga pelo não contribuinte
  deriving DecidableEq, Repr

structure ResPermuta where
  baseTornaHoje  : Nat   -- base tributável da torna recebida pelo regular
  ajusteRecebido : Nat
  valorRecebido  : Nat
  deriving DecidableEq, Repr

/-- Permuta entre regular e não contribuinte (§ 5º-A). O não contribuinte não constitui ajuste. -/
def resolverPermutaNC (m : ModoTorna) (p : Permuta) : ResPermuta :=
  if p.tornaPagaRegular > 0 then
    -- alínea "b": ajuste do imóvel dado acrescido da torna paga
    { baseTornaHoje := 0, ajusteRecebido := p.ajusteDado + p.tornaPagaRegular
      valorRecebido := p.valorDado + p.tornaPagaRegular }
  else
    let t := p.tornaPagaNC
    let ded :=
      match m with
      | .proporcional => if p.valorDado = 0 then 0 else min (p.ajusteDado * t / p.valorDado) t
      | _ => min p.ajusteDado t
    -- alínea "c": ajuste menos a torna, sem ficar negativo
    { baseTornaHoje := (match m with | .semDeducao => t | _ => t - ded)
      ajusteRecebido := p.ajusteDado - ded
      valorRecebido := p.valorDado - t }

/-- Permuta entre contribuintes regulares (§ 5º): o ajuste do imóvel dado é mantido e o texto é
omisso quanto à torna. Aqui o pagador de torna não a acrescenta ao ajuste. -/
def resolverPermutaRegReg (p : Permuta) : ResPermuta :=
  { baseTornaHoje := p.tornaPagaNC, ajusteRecebido := p.ajusteDado
    valorRecebido := p.valorDado + p.tornaPagaRegular - p.tornaPagaNC }

/-- Ganho latente (valor menos ajuste) antes e depois da permuta, incluindo a base tributada hoje.
Se a diferença é positiva, parte do ganho será tributada duas vezes; se negativa, parte escapa. -/
def deltaGanho (p : Permuta) (r : ResPermuta) : Int :=
  (r.baseTornaHoje : Int) + r.valorRecebido - r.ajusteRecebido - (p.valorDado - p.ajusteDado)

/-! ### Distrato / devolução -/

structure Distrato where
  valor            : Nat
  ajuste           : Nat
  tipo             : TipoImovel
  adquirente       : Adquirente
  restauraAjuste   : Bool   -- o ajuste extinto volta ao imóvel devolvido? (lei é omissa)
  restauraSocial   : Bool   -- o redutor social consumido volta a estar disponível?
  deriving Repr

/-- Tributo pago na revenda do imóvel após distrato integral (o vendedor revende pelo mesmo valor
a um não contribuinte). -/
def tributoRevendaPosDistrato (d : Distrato) : Nat :=
  let ajusteVolta :=
    if d.restauraAjuste then d.ajuste
    else match d.adquirente with | .regular => d.ajuste | .naoContribuinte => 0
  tributoAlienacao
    { valor := d.valor, ajuste := ajusteVolta, tipo := d.tipo
      socialJaUsado := !d.restauraSocial }

def tributoVendaOriginal (d : Distrato) : Nat :=
  tributoAlienacao { valor := d.valor, ajuste := d.ajuste, tipo := d.tipo, adquirente := d.adquirente }

/-- Devolução parcial: estorno proporcional do tributo (art. 47, §§ 8º e 12 aplicado por analogia) -/
def estornoProporcional (a : Alienacao) (devolvidoBps : Nat) : Nat :=
  devolucaoProporcional (tributoAlienacao a) devolvidoBps 10000

/-- Referência: tributo devido sobre o valor retido, mantidos os redutores integrais -/
def tributoRetido (a : Alienacao) (devolvidoBps : Nat) : Nat :=
  tributoAlienacao { a with valor := a.valor - a.valor * devolvidoBps / 10000 }

/-! ### Incorporação em parcelas (art. 262, § 4º; Dec. art. 380, §§ 4º e 6º) -/

def parcelasPrincipais (v n : Nat) : List Nat :=
  (List.range n).map fun i => if i + 1 == n then v - (v / n) * (n - 1) else v / n

def baseParcela (pago ajP socP : Nat) : Nat :=
  let b := pago - min ajP pago
  b - min socP b

structure ResParcelas where
  somaBases    : Nat
  somaDeducoes : Nat
  deriving Repr

/-- `sobrePrincipal = true` rateia os redutores pelo principal da parcela (Dec. art. 380, § 6º);
`false` rateia pelo valor efetivamente pago, com juros e correção (art. 255, § 1º, I e II). -/
def calcParcelas (v aj soc n jurosBps : Nat) (sobrePrincipal : Bool) : ResParcelas :=
  let ps := parcelasPrincipais v n
  ps.foldl
    (fun r p =>
      let pago := p * (10000 + jurosBps) / 10000
      let ref := if sobrePrincipal then p else pago
      let ajP := if v = 0 then 0 else aj * ref / v
      let socP := if v = 0 then 0 else soc * ref / v
      let b := baseParcela pago ajP socP
      { somaBases := r.somaBases + b, somaDeducoes := r.somaDeducoes + (pago - b) })
    ⟨0, 0⟩

/-! ### Teoremas -/

theorem base_le_valor (a : Alienacao) : baseAlienacao a ≤ a.valor := by
  simp only [baseAlienacao, baseAposAjuste, dedAjuste, dedSocial]; omega

/-- Piso zero: os dois redutores juntos nunca deduzem mais que o valor da operação -/
theorem deducoes_nao_excedem_valor (a : Alienacao) :
    dedAjuste a.valor a.ajuste + dedSocial a ≤ a.valor := by
  simp only [dedSocial, baseAposAjuste, dedAjuste]; omega

theorem base_mais_deducoes (a : Alienacao) :
    baseAlienacao a + dedAjuste a.valor a.ajuste + dedSocial a = a.valor := by
  simp only [baseAlienacao, baseAposAjuste, dedAjuste, dedSocial]; omega

theorem social_limitado (a : Alienacao) :
    dedSocial a ≤ socialDisponivel a.tipo a.socialJaUsado := by
  simp only [dedSocial]; omega

theorem aliqLocacao_le_aliqAlienacao (x : Nat) : aliqLocacao x ≤ aliqAlienacao x := by
  unfold aliqLocacao aliqAlienacao; omega

theorem aliqAlienacao_le (x : Nat) : aliqAlienacao x ≤ x := by
  unfold aliqAlienacao; omega

theorem tributo_zero_sem_base (a : Alienacao) (h : baseAlienacao a = 0) :
    tributoAlienacao a = 0 := by
  simp [tributoAlienacao, h]

theorem credito_adquirente_le_tributo (o : Origem) (adq : Adquirente) (t : Nat) :
    creditoAquisicaoImovel o adq t ≤ t := by
  cases o <;> cases adq <;> simp [creditoAquisicaoImovel]

theorem ret_sem_credito (adq : Adquirente) (t : Nat) :
    creditoAquisicaoImovel .incorporacaoRET adq t = 0 := by
  cases adq <;> simp [creditoAquisicaoImovel]

theorem materiais_limitados (c d : Nat) :
    creditoMateriaisConstrucao c d false ≤ d := by
  unfold creditoMateriaisConstrucao; simp; omega

theorem credito_contrapartida_zero (v : Nat) : creditoContrapartida v = 0 := rfl

theorem credito_insumo_le_destaque (v : Nat) : creditoInsumoObra v ≤ v * aliqRef / 10000 := by
  have h := credito_nunca_excede_destaque_sem_presumido
    { valorCentavos := v, aliquotaBps := aliqRef, regimeFornecedor := .regular
      regimeAdquirente := .regular, destinacao := .insumoOuRevenda, debitoExtinto := true
      credPresumidoBps := 0 } (by simp)
  simpa [creditoInsumoObra, impostoDestacado] using h

/-- Permuta com não contribuinte, leitura literal: o ganho latente é conservado (sem dupla
tributação nem escape) nas alíneas "a", "b" e "c" do § 5º-A, II. -/
theorem permuta_nc_literal_conserva (p : Permuta) (h2 : p.tornaPagaNC ≤ p.valorDado) :
    deltaGanho p (resolverPermutaNC .literal p) = 0 := by
  unfold deltaGanho resolverPermutaNC
  split <;> simp <;> omega

/-- Na leitura "sem dedução", a torna é tributada e consome ajuste: dupla tributação latente. -/
theorem permuta_nc_sem_deducao_dupla (p : Permuta) (h2 : p.tornaPagaNC ≤ p.valorDado)
    (h3 : p.tornaPagaRegular = 0) :
    deltaGanho p (resolverPermutaNC .semDeducao p) = (min p.ajusteDado p.tornaPagaNC : Nat) := by
  unfold deltaGanho resolverPermutaNC
  simp [h3]
  omega

/-- Entre contribuintes regulares com torna paga, o pagador não recompõe ajuste: o ganho latente
fica superavaliado exatamente pelo valor da torna (a lei trata o caso apenas no § 5º-A). -/
theorem permuta_regreg_torna_dupla (p : Permuta) (h : p.tornaPagaNC = 0) :
    deltaGanho p (resolverPermutaRegReg p) = p.tornaPagaRegular := by
  unfold deltaGanho resolverPermutaRegReg
  simp [h]
  omega

/-- Em parcelas, o rateio pelo principal nunca deduz mais que `aj + soc` -/
theorem baseParcela_le (pago ajP socP : Nat) : baseParcela pago ajP socP ≤ pago := by
  simp only [baseParcela]; omega

/-! ### 4. Busca combinatória -/

/-- 4.1 Alienação: vendas abaixo/acima do redutor social, ajuste alto, tipos e adquirentes -/
structure RelAlienacao where
  total               : Nat
  baseMaiorQueValor   : Nat  -- deve ser 0
  redutoresExcedem    : Nat  -- ajuste + social disponível > valor da operação
  socialNaoUsado      : Nat  -- social disponível e nada deduzido (ajuste consumiu a base)
  socialParcial       : Nat  -- social disponível, deduzido apenas parte
  ajusteExtinto       : Nat  -- ajuste > valor com adquirente não contribuinte (excedente perdido)
  ajusteInflado       : Nat  -- adquirente regular recebe ajuste > preço pago
  maxInflado          : Nat
  tributoZero         : Nat
  creditoMaiorTributo : Nat  -- deve ser 0
  exemplos            : List String
  deriving Repr

def valoresAlienacao : List Nat :=
  [1000000, 5000000, 9000000, 10000000, 10000001, 15000000, 30000000, 60000000, 120000000]

def ajustesAlienacao : List Nat :=
  [0, 2000000, 8000000, 10000000, 25000000, 70000000, 150000000]

def buscaAlienacao : RelAlienacao := Id.run do
  let mut r : RelAlienacao := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, []⟩
  for v in valoresAlienacao do
   for aj in ajustesAlienacao do
    for t in [TipoImovel.residencialNovo, .loteResidencial, .outro] do
     for u in [false, true] do
      for adq in [Adquirente.regular, .naoContribuinte] do
        let a : Alienacao := { valor := v, ajuste := aj, tipo := t, socialJaUsado := u, adquirente := adq }
        let disp := socialDisponivel t u
        let ded := dedSocial a
        let trib := tributoAlienacao a
        r := { r with total := r.total + 1 }
        if baseAlienacao a > v then r := { r with baseMaiorQueValor := r.baseMaiorQueValor + 1 }
        if aj + disp > v && disp > 0 then
          r := { r with redutoresExcedem := r.redutoresExcedem + 1
                        exemplos := if r.exemplos.length < 4 then
                          s!"redutores>valor: v={v} aj={aj} soc={disp} base={baseAlienacao a}" :: r.exemplos
                          else r.exemplos }
        if disp > 0 && ded = 0 then r := { r with socialNaoUsado := r.socialNaoUsado + 1 }
        if disp > 0 && ded > 0 && ded < disp then r := { r with socialParcial := r.socialParcial + 1 }
        if aj > v && adq == .naoContribuinte then r := { r with ajusteExtinto := r.ajusteExtinto + 1 }
        if aj > v && adq == .regular then
          r := { r with ajusteInflado := r.ajusteInflado + 1
                        maxInflado := Nat.max r.maxInflado (ajusteTransmitido a - v) }
        if trib = 0 then r := { r with tributoZero := r.tributoZero + 1 }
        if creditoAquisicaoImovel .contribuinteRegular adq trib > trib then
          r := { r with creditoMaiorTributo := r.creditoMaiorTributo + 1 }
  return r

#eval buscaAlienacao

/-- 4.2 Permutas (regular × não contribuinte e regular × regular) -/
structure RelPermuta where
  total        : Nat
  conserva     : Nat
  duplaTrib    : Nat   -- delta > 0: ganho tributado em duplicidade
  escape       : Nat   -- delta < 0: ganho que deixa de ser tributado
  maxDupla     : Nat
  maxEscape    : Nat
  exemplos     : List String
  deriving Repr

def valoresPermuta : List Nat := [5000000, 10000000, 20000000]
def ajustesPermuta : List Nat := [0, 3000000, 8000000, 10000000, 18000000]
def tornas : List Nat := [0, 1000000, 4000000, 9000000]

def buscaPermuta (modo : ModoTorna) (regReg : Bool) : RelPermuta := Id.run do
  let mut r : RelPermuta := ⟨0, 0, 0, 0, 0, 0, []⟩
  for v in valoresPermuta do
   for aj in ajustesPermuta do
    for ladoNC in [false, true] do
     for t in tornas do
      if ladoNC && t > v then continue
      let p : Permuta :=
        { valorDado := v, ajusteDado := aj
          tornaPagaRegular := if ladoNC then 0 else t
          tornaPagaNC := if ladoNC then t else 0 }
      let res := if regReg then resolverPermutaRegReg p else resolverPermutaNC modo p
      let d := deltaGanho p res
      r := { r with total := r.total + 1 }
      if d = 0 then r := { r with conserva := r.conserva + 1 }
      else if d > 0 then
        r := { r with duplaTrib := r.duplaTrib + 1, maxDupla := Nat.max r.maxDupla d.toNat
                      exemplos := if r.exemplos.length < 2 then
                        s!"dupla v={v} aj={aj} tornaReg={p.tornaPagaRegular} tornaNC={p.tornaPagaNC} delta={d}" :: r.exemplos
                        else r.exemplos }
      else
        r := { r with escape := r.escape + 1, maxEscape := Nat.max r.maxEscape (-d).toNat
                      exemplos := if r.exemplos.length < 2 then
                        s!"escape v={v} aj={aj} tornaReg={p.tornaPagaRegular} tornaNC={p.tornaPagaNC} delta={d}" :: r.exemplos
                        else r.exemplos }
  return r

#eval buscaPermuta .literal false
#eval buscaPermuta .semDeducao false
#eval buscaPermuta .proporcional false
#eval buscaPermuta .literal true

/-- Efeito de timing na leitura literal: imposto exigível hoje na torna recebida pelo regular,
comparado ao método proporcional. O literal desloca tributação para a revenda futura. -/
def difTimingTorna (v aj t : Nat) : Int :=
  let p : Permuta := { valorDado := v, ajusteDado := aj, tornaPagaRegular := 0, tornaPagaNC := t }
  let l := resolverPermutaNC .literal p
  let q := resolverPermutaNC .proporcional p
  (q.baseTornaHoje : Int) - l.baseTornaHoje

#eval difTimingTorna 10000000 8000000 4000000
#eval difTimingTorna 10000000 3000000 4000000

/-- 4.3 Incorporação em parcelas: arredondamento e juros -/
structure RelParcelas where
  total             : Nat
  maxPerdaArred     : Nat   -- dedução que deixa de ser aproveitada por truncamento (principal)
  maxExcessoJuros   : Nat   -- dedução a maior se o rateio usa o valor pago com juros
  casosExcesso      : Nat
  deriving Repr

def buscaParcelas : RelParcelas := Id.run do
  let mut r : RelParcelas := ⟨0, 0, 0, 0⟩
  for v in [10000001, 25000003, 60000007, 120000011] do
   for aj in [0, 7000001, 20000003] do
    for soc in [0, 10000000, 3000000] do
     for n in [2, 3, 7, 12, 60, 240] do
      for j in [0, 500, 1500] do
        let esperado := min (aj + soc) v
        let prin := calcParcelas v aj soc n j true
        let pago := calcParcelas v aj soc n j false
        let somaPago := ((parcelasPrincipais v n).map fun p => p * (10000 + j) / 10000).foldl (· + ·) 0
        r := { r with total := r.total + 1 }
        -- com juros zero, compara com a dedução ideal
        if j = 0 then
          let perda := esperado - prin.somaDeducoes.min esperado
          r := { r with maxPerdaArred := Nat.max r.maxPerdaArred perda }
        -- excesso: dedução acima do teto (ajuste + social) quando se rateia pelo valor pago
        let _ := somaPago
        if pago.somaDeducoes > esperado then
          r := { r with casosExcesso := r.casosExcesso + 1
                        maxExcessoJuros := Nat.max r.maxExcessoJuros (pago.somaDeducoes - esperado) }
  return r

#eval buscaParcelas

/-- 4.4 Locação residencial × comercial -/
structure RelLocacao where
  total           : Nat
  tributoZero     : Nat   -- aluguel integralmente absorvido pelo redutor
  mistoReduz      : Nat
  maxEfetivaResBps: Nat   -- maior alíquota efetiva residencial (bps do aluguel)
  menorEfetivaResBps: Nat
  comercialBps    : Nat
  cumulativaMenor : Nat   -- diferença entre as duas leituras do art. 261 (em bps)
  deriving Repr

def buscaLocacao : RelLocacao := Id.run do
  let mut r : RelLocacao := ⟨0, 0, 0, 0, 100000, 0, 0⟩
  for al in [30000, 60000, 60001, 90000, 150000, 300000, 600000, 1500000, 5000000, 20000000] do
    let com : Locacao := { aluguelMes := al, meses := 12, residencialBps := 0 }
    let res : Locacao := { com with residencialBps := 10000 }
    let mix : Locacao := { com with residencialBps := 5000 }
    let efRes := tributoLocacao res * 10000 / (al * 12)
    r := { r with total := r.total + 1
                  comercialBps := tributoLocacao com * 10000 / (al * 12) }
    if tributoLocacao res = 0 then r := { r with tributoZero := r.tributoZero + 1 }
    if tributoLocacao mix < tributoLocacao com && tributoLocacao mix > tributoLocacao res then
      r := { r with mistoReduz := r.mistoReduz + 1 }
    r := { r with maxEfetivaResBps := Nat.max r.maxEfetivaResBps efRes
                  menorEfetivaResBps := Nat.min r.menorEfetivaResBps efRes
                  cumulativaMenor := aliqLocacao aliqRef - aliqLocacaoCumulativa aliqRef }
  return r

#eval buscaLocacao

/-- Degrau de enquadramento da pessoa física: receita de locação e número de imóveis -/
def buscaDegrauPF : List (Nat × Nat × Bool × Bool) := Id.run do
  let mut xs := []
  for receita in [20000000, 24000000, 24000001, 28800000, 28800001, 40000000] do
    for n in [1, 3, 4] do
      xs := (receita, n, pfLocacaoAnoSeguinte receita n, pfLocacaoNoAno receita) :: xs
  return xs.reverse

#eval (buscaDegrauPF.filter fun (_, n, ano, no) => n ≤ 3 && no && !ano).length
#eval buscaDegrauPF.filter fun (_, n, ano, no) => n ≤ 3 && no && !ano

/-- 4.5 Distrato e devolução -/
structure RelDistrato where
  total             : Nat
  tributoExtra      : Nat   -- cenários em que a revenda paga mais que a venda original
  maxExtra          : Nat
  semRestauracao    : Nat
  estornoMaiorTrib  : Nat   -- deve ser 0
  estornoDiverge    : Nat   -- estorno proporcional ≠ recálculo sobre o valor retido
  maxDiverge        : Nat
  deriving Repr

def buscaDistrato : RelDistrato := Id.run do
  let mut r : RelDistrato := ⟨0, 0, 0, 0, 0, 0, 0⟩
  for v in [9000000, 15000000, 30000000, 60000000, 120000000] do
   for aj in [0, 8000000, 25000000] do
    for t in [TipoImovel.residencialNovo, .loteResidencial, .outro] do
     for adq in [Adquirente.regular, .naoContribuinte] do
      for ra in [true, false] do
       for rs in [true, false] do
        let d : Distrato := { valor := v, ajuste := aj, tipo := t, adquirente := adq
                              restauraAjuste := ra, restauraSocial := rs }
        let orig := tributoVendaOriginal d
        let reve := tributoRevendaPosDistrato d
        r := { r with total := r.total + 1 }
        if reve > orig then
          r := { r with tributoExtra := r.tributoExtra + 1
                        maxExtra := Nat.max r.maxExtra (reve - orig) }
          if !ra || !rs then r := { r with semRestauracao := r.semRestauracao + 1 }
        -- devolução parcial: estorno proporcional contra recálculo
        if ra && rs then
         for f in [2500, 5000, 7500, 10000] do
          let a : Alienacao := { valor := v, ajuste := aj, tipo := t, adquirente := adq }
          let est := estornoProporcional a f
          let exato := tributoAlienacao a - tributoRetido a f
          if est > tributoAlienacao a then r := { r with estornoMaiorTrib := r.estornoMaiorTrib + 1 }
          if est != exato then
            r := { r with estornoDiverge := r.estornoDiverge + 1
                          maxDiverge := Nat.max r.maxDiverge (Int.natAbs ((est : Int) - exato)) }
  return r

#eval buscaDistrato

/-- 4.6 Carga efetiva: incorporação × venda direta × permuta de terreno × RET -/
structure Rota where
  tributo : Nat
  credito : Nat
  deriving Repr

def rotaLiquido (r : Rota) : Int := (r.tributo : Int) - r.credito

/-- `n` unidades de valor `u`, terreno `l` e insumos `k`. Soma por unidade (art. 262, § 4º). -/
def baseUnidades (qtd u ajUnidade : Nat) (t : TipoImovel) : Nat :=
  qtd * baseAlienacao { valor := u, ajuste := ajUnidade, tipo := t }

def tributoDeBase (b : Nat) : Nat := b * aliqAlienacao aliqRef / 10000

/-- Incorporação com terreno comprado de não contribuinte (ajuste = valor de aquisição, art. 258, III) -/
def rotaIncorporacao (n u l k : Nat) : Rota :=
  { tributo := tributoDeBase (baseUnidades n u (l / n) .residencialNovo)
    credito := creditoInsumoObra k }

/-- Revenda de imóveis usados pelo mesmo contribuinte regular: sem redutor social -/
def rotaVendaDireta (n u l k : Nat) : Rota :=
  { tributo := tributoDeBase (baseUnidades n u (l / n) .outro)
    credito := creditoInsumoObra k }

/-- Terreno pago com `np` unidades (permuta, § 5º-A). O valor permutado fica fora da base (§ 2º, I e
§ 3º) e o ajuste do terreno é o das unidades dadas (zero, pois a construir). Só as unidades
vendidas consomem o redutor social. -/
def rotaPermuta (n np u k : Nat) : Rota :=
  { tributo := tributoDeBase (baseUnidades (n - np) u 0 .residencialNovo)
    credito := creditoInsumoObra k }

/-- RET: 2,08% da receita, sem créditos nem redutores (Dec. art. 461) -/
def rotaRET (n u : Nat) : Rota :=
  { tributo := n * u * 208 / 10000, credito := 0 }

structure RelRotas where
  total             : Nat
  permutaPiorQueInc : Nat   -- permuta com carga líquida maior que a incorporação
  maxDifPermuta     : Nat   -- (centavos)
  maxDifBps         : Nat   -- bps da receita
  vendaDiretaPior   : Nat
  maxDifVendaDireta : Nat
  retPiorQueRegular : Nat
  retMelhorQueRegular : Nat
  exemplos          : List String
  deriving Repr

def buscaRotas : RelRotas := Id.run do
  let mut r : RelRotas := ⟨0, 0, 0, 0, 0, 0, 0, 0, []⟩
  for n in [10, 20, 40] do
   for np in [1, 2, 4] do
    for u in [20000000, 40000000, 80000000, 150000000] do
     for kb in [0, 1500, 3000, 5000, 7000] do
      let l := np * u
      let v := n * u
      let k := v * kb / 10000
      let inc := rotaIncorporacao n u l k
      let dir := rotaVendaDireta n u l k
      let per := rotaPermuta n np u k
      let ret := rotaRET n u
      r := { r with total := r.total + 1 }
      if rotaLiquido per > rotaLiquido inc then
        let dif := (rotaLiquido per - rotaLiquido inc).toNat
        r := { r with permutaPiorQueInc := r.permutaPiorQueInc + 1
                      maxDifPermuta := Nat.max r.maxDifPermuta dif
                      maxDifBps := Nat.max r.maxDifBps (dif * 10000 / v)
                      exemplos := if r.exemplos.length < 2 then
                        s!"n={n} np={np} u={u} insumos={kb}bps inc={rotaLiquido inc} perm={rotaLiquido per}" :: r.exemplos
                        else r.exemplos }
      if rotaLiquido dir > rotaLiquido inc then
        r := { r with vendaDiretaPior := r.vendaDiretaPior + 1
                      maxDifVendaDireta := Nat.max r.maxDifVendaDireta
                        (rotaLiquido dir - rotaLiquido inc).toNat }
      if rotaLiquido ret > rotaLiquido inc then
        r := { r with retPiorQueRegular := r.retPiorQueRegular + 1 }
      if rotaLiquido ret < rotaLiquido inc then
        r := { r with retMelhorQueRegular := r.retMelhorQueRegular + 1 }
  return r

#eval buscaRotas

/-- Menor percentual de insumos (bps do preço, passo de 1%) a partir do qual o regime regular
(incorporação) tem carga líquida menor ou igual à do RET -/
def kBreakEvenRET (n np u : Nat) : Nat := Id.run do
  let v := n * u
  for kb in List.range 101 do
    let k := v * (kb * 100) / 10000
    if rotaLiquido (rotaIncorporacao n u (np * u) k) ≤ rotaLiquido (rotaRET n u) then
      return kb * 100
  return 10000

#eval [kBreakEvenRET 20 4 40000000, kBreakEvenRET 20 1 40000000, kBreakEvenRET 40 2 150000000,
       kBreakEvenRET 10 1 20000000]

/-- Carga líquida efetiva (bps da receita) das rotas num caso típico: 20 unidades de R$ 400 mil,
terreno = 4 unidades, insumos = 50% do preço -/
def cargaTipica : List (String × Int) :=
  let n := 20; let np := 4; let u := 40000000; let v := n * u; let k := v / 2
  let l := np * u
  [("incorporacao", rotaLiquido (rotaIncorporacao n u l k) * 10000 / v),
   ("vendaDireta",  rotaLiquido (rotaVendaDireta n u l k) * 10000 / v),
   ("permuta",      rotaLiquido (rotaPermuta n np u k) * 10000 / v),
   ("RET",          rotaLiquido (rotaRET n u) * 10000 / v)]

#eval cargaTipica

end BrTaxChecks.BensImoveis
