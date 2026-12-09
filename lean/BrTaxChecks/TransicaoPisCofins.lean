import BrTaxChecks.Transicao

namespace BrTaxChecks.TransicaoPisCofins

open BrTaxChecks.Transicao

/-!
Transição do PIS/COFINS para a CBS em 1º/1/2027: regime não cumulativo (Leis 10.637/2002 e
10.833/2003) e regime cumulativo (Lei 9.718/1998).

Corpus lido (ids em `data/ast_json/all_nodes.json`, que traz o texto integral que os `.txt` temáticos
só citam em parte):
* `LCP214:art.378` a `art.383` (créditos de PIS/COFINS na extinção, devolução em 2027, parcelados,
  estoque de abertura, preferência e prazo de 5 anos); `LCP214:art.384` e `art.385` tratam da
  compensação de benefícios onerosos de ICMS e não contêm regra de PIS/COFINS;
* `DEC12955:art.602` a `art.613` (regulamento dos mesmos arts. 378 a 383);
* `LEI9718:art.3:par.2:inc.I`, `LEI10637:art.3` e `art.5`, `LEI10833:art.3`, `art.6`, `art.10`
  (`pis_cofins_core.txt`);
* `LCP214:art.408:par.3` (regime de caixa) e `LCP214:art.542:inc.X, XVIII, XXI` com
  `LCP214:art.544:inc.III` (revogação e produção de efeitos).

Correção de premissa: quem revoga a Lei 9.718 (arts. 2º a 8º-B) e os dispositivos das Leis 10.637 e
10.833 é o **art. 542** (X, XVIII, XXI), com efeitos de 1º/1/2027 pelo art. 544, III. O art. 544 só fixa
a vigência. Os arts. 378 a 383 caem no inciso VI do art. 544 (efeitos desde 1º/1/2026), isto é, já
vigoram antes da revogação.

Convenções: valores em centavos, alíquotas em basis points, como em `Transicao`. As alíquotas de
9,25% (1,65% + 7,6%) estão nas Leis 10.637 art. 2º e 10.833 art. 2º. A alíquota cumulativa de 3,65%
soma COFINS 3% (Lei 9.718 art. 8º, no corpus) e PIS 0,65% (MP 2.158-35 art. 2º / Lei 9.715, fora do corpus).

Natureza das conclusões (separadas nas seções):
* literal: decorre do texto lido;
* dependente de interpretação: o texto admite duas leituras e o modelo calcula as duas;
* sem dispositivo no corpus: o corpus não contém a regra; não se afirma que ela não exista fora dele.
-/

/-! ### 1. Perfis e alíquotas -/

inductive Perfil where
  | naoCumulativo | cumulativo
  deriving DecidableEq, Repr

/-- Lei 10.637 art. 2º + Lei 10.833 art. 2º (9,25%); Lei 9.718 art. 8º + PIS 0,65% (3,65%). -/
def Perfil.aliqBps : Perfil → Nat
  | .naoCumulativo => 925
  | .cumulativo => 365

def perfis : List Perfil := [.naoCumulativo, .cumulativo]

/-! ### 2. Devolução em jan/2027 de venda de dez/2026 (art. 379)

Sem o art. 379 o modelo é o de `Transicao.avaliar` (Teorema 1 original). O art. 379 dá ao vendedor,
na devolução recebida a partir de 1º/1/2027 de venda anterior, crédito de CBS "correspondente ao valor
das contribuições referidas no caput do art. 378 que tenham incidido sobre as respectivas operações",
utilizável só contra CBS, sem outros tributos nem ressarcimento (parágrafo único), com extinção em 5
anos (art. 383). O regime cumulativo não tem mais base de PIS/COFINS em 2027 para excluir a venda
cancelada (Lei 9.718 art. 3º, § 2º, I, revogado pelo art. 542, X), então o art. 379 é a única via.
Observação literal: o inciso I diz "vendas canceladas e descontos incondicionais", não "devolvidas". -/

/-- IBS/CBS de teste de 2026 (0,9% + 0,1%), igual a `Transicao.debito` de `.cbs` e `.ibs` em 2026. -/
def kTeste (V : Nat) : Nat := V * 90 / 10000 + V * 10 / 10000

def pcDebito (pf : Perfil) (V : Nat) : Nat := V * pf.aliqBps / 10000

structure Venda2026 where
  pf            : Perfil
  disp          : Bool  -- IBS/CBS de 2026 dispensado (art. 348, § 1º); false = compensado com PIS/COFINS
  caixaPendente : Bool  -- regime de caixa (art. 408, § 3º) e devolução antes do recebimento
  V             : Nat
  deriving Repr

/-- PIS/COFINS efetivamente pago. Com regime de caixa e devolução antes do recebimento nada foi pago
(art. 408, § 3º, II: a exigência ocorre no recebimento). -/
def pcPago (s : Venda2026) : Nat :=
  if s.caixaPendente then 0
  else if s.disp then pcDebito s.pf s.V else pcDebito s.pf s.V - kTeste s.V

/-- IBS/CBS de teste efetivamente recolhido em 2026. -/
def testeCaixa (s : Venda2026) : Nat := if s.disp then 0 else kTeste s.V

/-- "Que tenham incidido" (art. 379): `bruta` = débito de PIS/COFINS do fato gerador (competência,
art. 408, § 3º, I); `pago` = o que efetivamente saiu do caixa. O texto admite as duas leituras. -/
inductive Leitura where
  | bruta | pago
  deriving DecidableEq, Repr

def credito379 (l : Leitura) (s : Venda2026) : Nat :=
  match l with
  | .bruta => pcDebito s.pf s.V
  | .pago => pcPago s

/-- Recuperado na devolução integral: crédito do art. 379 (se aplicado) e estorno do IBS/CBS de teste
(`Transicao.estornoOriginal`, art. 47, §§ 8º e 12). -/
def recuperado (com379 : Bool) (l : Leitura) (s : Venda2026) : Nat :=
  (if com379 then credito379 l s else 0) + kTeste s.V

def desembolso (s : Venda2026) : Nat := pcPago s + testeCaixa s

/-- Positivo: o contribuinte recupera mais do que pagou. Negativo: perda nominal. -/
def liquido (com379 : Bool) (l : Leitura) (s : Venda2026) : Int :=
  (recuperado com379 l s : Int) - desembolso s

/-- Sem art. 379, com compensação (art. 348): perda de PIS/COFINS pago, igual à do `Transicao`. -/
theorem t1b_sem379_compensado (pf : Perfil) (V : Nat) (l : Leitura) :
    liquido false l ⟨pf, false, false, V⟩ = -((pcDebito pf V - kTeste V : Nat) : Int) := by
  cases pf <;> simp [liquido, recuperado, desembolso, pcPago, testeCaixa, pcDebito, kTeste,
    Perfil.aliqBps] <;> omega

/-- Sem art. 379, com IBS/CBS dispensado: perda de todo o PIS/COFINS pago e ganho do estorno de teste. -/
theorem t1b_sem379_dispensado (pf : Perfil) (V : Nat) (l : Leitura) :
    liquido false l ⟨pf, true, false, V⟩ = (kTeste V : Int) - pcDebito pf V := by
  cases pf <;> simp [liquido, recuperado, desembolso, pcPago, testeCaixa, pcDebito, kTeste,
    Perfil.aliqBps] <;> omega

theorem kTeste_le (pf : Perfil) (V : Nat) : kTeste V ≤ pcDebito pf V := by
  cases pf <;> simp [kTeste, pcDebito, Perfil.aliqBps] <;> omega

/-- Com art. 379, leitura `bruta` e compensação: sobra `kTeste` (o IBS/CBS de teste que já foi
compensado com PIS/COFINS volta duas vezes: no crédito de PIS/COFINS bruto e no estorno de teste). -/
theorem t1b_com379_bruta_compensado (pf : Perfil) (V : Nat) :
    liquido true .bruta ⟨pf, false, false, V⟩ = (kTeste V : Int) := by
  have h := kTeste_le pf V
  simp only [liquido, recuperado, credito379, desembolso, pcPago, testeCaixa]
  simp
  omega

/-- Com art. 379, leitura `pago` e compensação: neutro (o contribuinte recupera o que pagou). -/
theorem t1b_com379_pago_compensado (pf : Perfil) (V : Nat) :
    liquido true .pago ⟨pf, false, false, V⟩ = 0 := by
  cases pf <;> simp [liquido, recuperado, credito379, desembolso, pcPago, testeCaixa, pcDebito,
    kTeste, Perfil.aliqBps] <;> omega

/-- Com IBS/CBS dispensado em 2026, o estorno de teste de 2027 não tem caixa correspondente: sobra
`kTeste`, em qualquer leitura. O art. 379 não fecha esse ganho (ele só repõe o PIS/COFINS). -/
theorem t1b_com379_dispensado (pf : Perfil) (V : Nat) (l : Leitura) :
    liquido true l ⟨pf, true, false, V⟩ = (kTeste V : Int) := by
  cases pf <;> cases l <;> simp [liquido, recuperado, credito379, desembolso, pcPago, testeCaixa,
    pcDebito, kTeste, Perfil.aliqBps] <;> omega

/-- Regime de caixa, devolução antes do recebimento, leitura `bruta`: crédito sem PIS/COFINS pago.
A sobra é pelo menos o débito de PIS/COFINS (3,65% no cumulativo). -/
theorem t1b_caixa_pendente_bruta (pf : Perfil) (disp : Bool) (V : Nat) :
    (pcDebito pf V : Int) ≤ liquido true .bruta ⟨pf, disp, true, V⟩ := by
  cases pf <;> cases disp <;> simp [liquido, recuperado, credito379, desembolso, pcPago, testeCaixa,
    pcDebito, kTeste, Perfil.aliqBps] <;> omega

/-- Mesma situação com leitura `pago`: não há crédito, e o resultado é o estorno de teste menos o teste
recolhido. -/
theorem t1b_caixa_pendente_pago (pf : Perfil) (disp : Bool) (V : Nat) :
    liquido true .pago ⟨pf, disp, true, V⟩ = (kTeste V : Int) - testeCaixa ⟨pf, disp, true, V⟩ := by
  cases pf <;> cases disp <;> simp [liquido, recuperado, credito379, desembolso, pcPago, testeCaixa,
    pcDebito, kTeste, Perfil.aliqBps]

/-- Consistência com `Transicao.avaliar` (política `original`): a perda e o ganho do modelo
anterior, em R$ 10.000,00, coincidem com `liquido false` nos dois perfis. -/
example : (avaliar { pisCofinsBps := 925 } 2026 false 1000000 10000).perdaOrig = 82500 := by decide
example : (avaliar { pisCofinsBps := 365 } 2026 false 1000000 10000).perdaOrig = 26500 := by decide
example : (avaliar { pisCofinsBps := 365 } 2026 true 1000000 10000).perdaOrig = 36500 := by decide
example : (avaliar { pisCofinsBps := 365 } 2026 true 1000000 10000).ganhoOrig = 10000 := by decide
example : liquido false .bruta ⟨.cumulativo, false, false, 1000000⟩ = -26500 := by decide
example : liquido false .bruta ⟨.cumulativo, true, false, 1000000⟩ = -26500 := by decide

/-- O crédito do art. 379 só se usa contra CBS e extingue-se em 5 anos (art. 383). `debitos` são os
débitos mensais de CBS a partir da apropriação; o que exceder a soma dos 60 primeiros meses é perdido. -/
def usoCbs (credito : Nat) (debitos : List Nat) : Nat := min credito (debitos.take 60).sum

def perdaPrazo (credito : Nat) (debitos : List Nat) : Nat := credito - usoCbs credito debitos

theorem perda_prazo_zero_iff (c : Nat) (d : List Nat) :
    perdaPrazo c d = 0 ↔ c ≤ (d.take 60).sum := by
  unfold perdaPrazo usoCbs; omega

/-- Sem débito de CBS em 5 anos (por exemplo, só operações isentas ou de alíquota zero), todo o crédito
se perde: não há ressarcimento (art. 379, parágrafo único). -/
theorem perda_total_sem_cbs (c : Nat) (d : List Nat) (h : (d.take 60).sum = 0) :
    perdaPrazo c d = c := by
  unfold perdaPrazo usoCbs; omega

/-! ### 3. Estoque de abertura (arts. 381 a 383; Decreto 12.955, arts. 605 a 611) -/

inductive Origem where
  | nc | cum | simples | zeroOuIsento
  deriving DecidableEq, Repr

/-- PIS/COFINS embutido no preço de aquisição, em bps do custo. Para `simples` o valor é ilustrativo
(a fração de PIS/COFINS no DAS varia por anexo e faixa e não está no corpus). -/
def Origem.embutidoBps (simplesBps : Nat) : Origem → Nat
  | .nc => 925
  | .cum => 365
  | .simples => simplesBps
  | .zeroOuIsento => 0

inductive Natureza where
  | revenda | insumo | imobilizado | usoConsumo | imovel
  deriving DecidableEq, Repr

structure Item where
  custo        : Nat
  origem       : Origem
  natureza     : Natureza
  novo         : Bool
  importado    : Bool
  pcImportPago : Nat   -- PIS/COFINS-Importação efetivamente pago, sem o adicional (art. 381, § 3º, II)
  deriving Repr

structure Empresa where
  pf           : Perfil
  regularCbs   : Bool  -- sujeita ao regime regular da CBS em 2027 (caput do art. 381)
  rateioCumBps : Nat   -- NC com receitas cumulativas: parcela de estoque sob os §§ 7º a 9º do art. 3º
  simplesMigra : Bool  -- optante do Simples em 2026 que migra: o inciso I não a cobre literalmente
  deriving Repr

/-- Fração do estoque coberta pelos incisos I e III do art. 381 (em bps). -/
def baseCoberta (e : Empresa) : Nat :=
  if !e.regularCbs then 0
  else if e.simplesMigra then 0
  else match e.pf with
    | .cumulativo => 10000
    | .naoCumulativo => e.rateioCumBps

/-- Art. 381, § 1º: bens novos, de PJ domiciliada no País ou importados, não isentos, não de alíquota
zero, suspensos ou não incididos, não de uso e consumo, fora do imobilizado e dos imóveis. -/
def itemElegivel (it : Item) : Bool :=
  it.novo && (it.natureza == .revenda || it.natureza == .insumo) && it.origem != .zeroOuIsento

/-- Art. 381, § 3º: 9,25% do estoque nacional; no importado, o PIS/COFINS-Importação efetivamente pago. -/
def presumido381 (e : Empresa) (it : Item) : Nat :=
  if !itemElegivel it then 0
  else if it.importado then it.pcImportPago * baseCoberta e / 10000
  else it.custo * 925 / 10000 * baseCoberta e / 10000

/-- Crédito de PIS/COFINS que um comprador não cumulativo teria apropriado em 2026 sobre o mesmo item
(Lei 10.833 art. 3º, I, e § 1º, I), sem a vedação do § 2º, II. -/
def creditoNc (it : Item) : Nat :=
  if it.origem == .zeroOuIsento then 0 else it.custo * 925 / 10000

/-- Excedente do presumido sobre o PIS/COFINS embutido no custo (positivo = ganho frente ao ônus). -/
def excedenteSobreEmbutido (sb : Nat) (e : Empresa) (it : Item) : Int :=
  (presumido381 e it : Int) - (it.custo * it.origem.embutidoBps sb / 10000 : Nat)

/-- Paridade com o comprador não cumulativo: zero quando o presumido iguala o crédito que um
contribuinte não cumulativo teria tido. -/
def diferencaParidade (e : Empresa) (it : Item) : Int :=
  (presumido381 e it : Int) - creditoNc it

def empCum : Empresa := ⟨.cumulativo, true, 0, false⟩

def itemRev (o : Origem) (c : Nat) : Item := ⟨c, o, .revenda, true, false, 0⟩

/-- Cumulativo com revenda nacional: presumido = 9,25% do custo, qualquer que seja a origem elegível. -/
theorem presumido_cum_nacional (o : Origem) (c : Nat) (h : o ≠ .zeroOuIsento) :
    presumido381 empCum (itemRev o c) = c * 925 / 10000 := by
  cases o <;> simp_all [presumido381, itemElegivel, itemRev, empCum, baseCoberta]

/-- Paridade literal: para o mesmo item elegível, o cumulativo recebe exatamente o crédito que um
não cumulativo teria apropriado. O 9,25% não é ganho "extra" frente ao par não cumulativo; é maior
que o ônus embutido quando o fornecedor foi cumulativo (3,65%) ou do Simples. -/
theorem presumido_cum_paridade (o : Origem) (c : Nat) (h : o ≠ .zeroOuIsento) :
    diferencaParidade empCum (itemRev o c) = 0 := by
  unfold diferencaParidade
  rw [presumido_cum_nacional o c h]
  cases o <;> simp_all [creditoNc, itemRev]

/-- Excedente sobre o ônus embutido quando o fornecedor era cumulativo: `c*925/10000 - c*365/10000`. -/
theorem excedente_fornecedor_cumulativo (c : Nat) :
    excedenteSobreEmbutido 0 empCum (itemRev .cum c)
      = (c * 925 / 10000 : Nat) - (c * 365 / 10000 : Nat) := by
  simp [excedenteSobreEmbutido, presumido381, itemElegivel, itemRev, empCum, baseCoberta,
    Origem.embutidoBps]

/-- Itens fora do § 1º do art. 381 não geram crédito: imobilizado, uso e consumo, imóvel, usado,
alíquota zero ou isento. -/
theorem sem_credito_fora_do_par1 (e : Empresa) (c : Nat) (n : Natureza) (h : n = .imobilizado ∨ n = .usoConsumo ∨ n = .imovel) :
    presumido381 e ⟨c, .nc, n, true, false, 0⟩ = 0 := by
  rcases h with h | h | h <;> subst h <;> simp [presumido381, itemElegivel]

theorem sem_credito_zero_ou_isento (e : Empresa) (c : Nat) :
    presumido381 e ⟨c, .zeroOuIsento, .revenda, true, false, 0⟩ = 0 := by
  simp [presumido381, itemElegivel]

/-- O Simples que migra para o regime regular em 2027 não é coberto literalmente pelo inciso I. -/
theorem simples_migrado_sem_credito (it : Item) :
    presumido381 ⟨.cumulativo, true, 0, true⟩ it = 0 := by
  simp [presumido381, baseCoberta]

/-- Quem não é regular na CBS em 2027 (Simples) não apropria presumido (caput do art. 381). -/
theorem nao_regular_sem_credito (pf : Perfil) (r : Nat) (s : Bool) (it : Item) :
    presumido381 ⟨pf, false, r, s⟩ it = 0 := by
  simp [presumido381, baseCoberta]

/-- Apropriação até o último dia de junho/2027 (art. 381, § 4º, I): `mes` é o mês de 2027 (1 a 12). -/
def creditoNoPrazo (mes c : Nat) : Nat := if mes ≤ 6 then c else 0

theorem perde_credito_apos_junho (mes c : Nat) (h : 7 ≤ mes) : creditoNoPrazo mes c = 0 := by
  unfold creditoNoPrazo; simp; omega

/-- 12 parcelas mensais iguais (art. 381, § 4º, II): o resíduo da divisão inteira não é distribuído. -/
def parcela12 (c : Nat) : Nat := c / 12

def residuo12 (c : Nat) : Nat := c - 12 * (c / 12)

theorem residuo12_lt (c : Nat) : residuo12 c < 12 := by unfold residuo12; omega

theorem residuo12_zero_iff (c : Nat) : residuo12 c = 0 ↔ 12 ∣ c := by
  unfold residuo12
  constructor
  · intro h; exact ⟨c / 12, by omega⟩
  · intro ⟨k, hk⟩; subst hk; omega

/-- Uso mensal: cada parcela só se compensa com o débito de CBS do mês (art. 381, § 4º, III). O texto
não diz se a parcela não usada acumula. `usoPerde`: não acumula; `usoAcumula`: acumula o saldo. -/
def usoPerde (parc : Nat) (debs : List Nat) : Nat := (debs.map (min parc)).sum

def usoAcumula (parc : Nat) (debs : List Nat) : Nat :=
  (debs.foldl (fun (acc : Nat × Nat) d =>
    let disp := acc.1 + parc
    let u := min disp d
    (disp - u, acc.2 + u)) (0, 0)).2

theorem usoPerde_le (parc : Nat) (debs : List Nat) : usoPerde parc debs ≤ debs.length * parc := by
  unfold usoPerde
  induction debs with
  | nil => simp
  | cons d t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 : min parc d ≤ parc := Nat.min_le_left _ _
    have h2 : (t.length + 1) * parc = t.length * parc + parc := Nat.succ_mul _ _
    omega

/-- Se o débito de CBS cobre a parcela em todo mês, o uso é integral nas 12 parcelas. -/
theorem usoPerde_integral (parc : Nat) (debs : List Nat) (h : ∀ d ∈ debs, parc ≤ d) :
    usoPerde parc debs = debs.length * parc := by
  unfold usoPerde
  induction debs with
  | nil => simp
  | cons d t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 : parc ≤ d := h d (List.mem_cons_self _ _)
    have h3 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have h2 : (t.length + 1) * parc = t.length * parc + parc := Nat.succ_mul _ _
    have h4 : min parc d = parc := Nat.min_eq_left h1
    omega

/-- Estorno na devolução de bens do estoque de abertura: só o Decreto 12.955, art. 611, o prevê
("ensejarão o estorno"). Nos arts. 378 a 383 da LC 214 não há regra equivalente. É premissa normativa
do modelo, proporcional à devolução (como no art. 47, § 8º). -/
def estornoEstoque (c bps : Nat) : Nat := NaoCumulatividade.devolucaoProporcional c bps 10000

/-- Política `debitar`: o estorno é lançado como débito de CBS, inclusive sobre parcelas já usadas. -/
def retencaoDebitar (_c _usadas _bps : Nat) : Nat := 0

/-- Política `cortar`: o estorno só reduz as parcelas ainda não apropriadas (`c - usadas`). O que
excede isso fica retido: crédito sobre bem que voltou ao fornecedor. -/
def retencaoCortar (c usadas bps : Nat) : Nat :=
  estornoEstoque c bps - min (estornoEstoque c bps) (c - usadas)

/-- Depois das 12 parcelas usadas (`usadas = c`), o corte não alcança nada e o estorno inteiro fica retido. -/
theorem retencao_cortar_apos_uso_total (c bps : Nat) :
    retencaoCortar c c bps = estornoEstoque c bps := by
  unfold retencaoCortar; omega

theorem retencao_cortar_zero_se_cabe (c usadas bps : Nat) (h : estornoEstoque c bps ≤ c - usadas) :
    retencaoCortar c usadas bps = 0 := by
  unfold retencaoCortar; omega

/-! ### 4. Saldo credor, parcelados e comprador não cumulativo (arts. 378 e 380) -/

inductive Destino where
  | cbs | ressarcimento | compensacaoFederal
  deriving DecidableEq, Repr

/-- Art. 378, III: compensação com a CBS sempre. Art. 378, IV: ressarcimento ou compensação com
outros tributos federais só se a legislação extinta já os permitisse na data de extinção. No corpus,
isso ocorre nos créditos vinculados à exportação (Lei 10.637 art. 5º, §§ 1º e 2º; Lei 10.833 art. 6º,
§§ 1º a 3º). -/
def destinoPermitido (vinculadoExportacao : Bool) : Destino → Bool
  | .cbs => true
  | _ => vinculadoExportacao

theorem saldo_sem_exportacao_so_cbs (d : Destino) :
    destinoPermitido false d = true ↔ d = .cbs := by
  cases d <;> simp [destinoPermitido]

theorem saldo_exportacao_todos (d : Destino) : destinoPermitido true d = true := by
  cases d <;> simp [destinoPermitido]

/-- Art. 380: parcelas de 1/48 (Lei 10.833 art. 3º, § 14, estendido ao PIS pelo art. 15, II) com a
alíquota fixada na extinção (§ 2º, 9,25%). -/
def credito48 (valorAquisicao : Nat) : Nat := valorAquisicao * 925 / 10000

def parcela48 (c : Nat) : Nat := c / 48

def remanescente48 (c apropriadas : Nat) : Nat := (48 - apropriadas) * parcela48 c

/-- Art. 380, § 3º: a alienação antes de completar as parcelas extingue o direito às restantes. -/
def perdaAlienacao (c apropriadas : Nat) (alienado : Bool) : Nat :=
  if alienado then remanescente48 c apropriadas else 0

theorem remanescente48_le (c m : Nat) : remanescente48 c m ≤ c := by
  unfold remanescente48 parcela48
  have h1 : (48 - m) * (c / 48) ≤ 48 * (c / 48) := Nat.mul_le_mul_right _ (by omega)
  have h2 : 48 * (c / 48) ≤ c := Nat.mul_div_le c 48
  omega

theorem remanescente48_zero_apos_48 (c m : Nat) (h : 48 ≤ m) : remanescente48 c m = 0 := by
  unfold remanescente48
  have : 48 - m = 0 := by omega
  rw [this]; simp

/-- Assimetria literal (art. 381, § 1º, IV, a): o imobilizado adquirido em 2026 por contribuinte
cumulativo não gera presumido, e não há parcelado de PIS/COFINS em curso (o cumulativo não apropriava
crédito). O par não cumulativo mantém o remanescente. -/
theorem imobilizado_cumulativo_sem_transicao (c : Nat) :
    presumido381 empCum ⟨c, .nc, .imobilizado, true, false, 0⟩ = 0 :=
  sem_credito_fora_do_par1 empCum c .imobilizado (Or.inl rfl)

/-- Comprador não cumulativo que devolve em 2027 compra feita em 2026: o crédito de 9,25% que apropriou
permanece, porque os arts. 378 a 383 não mandam estorná-lo (o art. 379 trata do vendedor, e o § 13
do art. 3º da Lei 10.833 lista furto, roubo, deterioração e similares, não devolução). Exposição do
Fisco = crédito retido, qualquer que seja o regime do vendedor. SEM DISPOSITIVO NO CORPUS: pode haver
regra de estorno fora dele (regulamento infralegal). -/
def exposicaoComprador (comprador : Perfil) (V : Nat) : Nat :=
  match comprador with
  | .naoCumulativo => V * 925 / 10000
  | .cumulativo => 0

theorem exposicao_comprador_nc (V : Nat) : exposicaoComprador .naoCumulativo V = V * 925 / 10000 :=
  rfl

theorem exposicao_comprador_cum (V : Nat) : exposicaoComprador .cumulativo V = 0 := rfl

theorem exposicao_comprador_positiva (V : Nat) (h : 11 ≤ V) :
    0 < exposicaoComprador .naoCumulativo V := by
  simp [exposicaoComprador]; omega

/-! ### 5. Dependência do ADCT art. 135 (reavaliação em `Transicao.dependencias`)

`Transicao.dependencias` marca como FALHA a dependência de "créditos de PIS/COFINS vigente na data da
extinção" das Leis 10.637 e 10.833, revogadas em 1º/1/2027. Os arts. 378 (IV) e 380 (§ 2º) da LC 214
preveem expressamente a aplicação da legislação vigente na data da extinção e vigoram desde 1º/1/2026
(art. 544, VI). -/

def dependenciaAdct135ViaLc214 : Dependencia :=
  ⟨"ADCT art. 135 via LC 214 arts. 378, IV e 380, § 2º", "arts. 378 e 380 da LC 214 (legislação 'vigente na data da extinção')",
    2027, (efeito 378).1, 9999⟩

theorem arts_378_a_383_vigoram_antes_de_2027 :
    [378, 379, 380, 381, 382, 383].all (fun a => (efeito a).1 < 2027) = true := by decide

theorem dependencia_adct135_fecha : dependenciaFalha dependenciaAdct135ViaLc214 = false := by decide

/-! ### 6. Busca combinatória -/

def vendaV : Nat := 1000000  -- R$ 10.000,00

def nomeLeitura : Leitura → String
  | .bruta => "bruta"
  | .pago => "pago "

def nomePerfil : Perfil → String
  | .naoCumulativo => "NC "
  | .cumulativo => "CUM"

/-- Todas as vendas de dez/2026 (regime de caixa só no cumulativo). -/
def vendas : List Venda2026 :=
  perfis.flatMap fun pf =>
    [false, true].flatMap fun disp =>
      (if pf == .cumulativo then [false, true] else [false]).map fun cx => ⟨pf, disp, cx, vendaV⟩

#eval show IO Unit from do
  IO.println "== A. Devolução em jan/2027 de venda de dez/2026 (R$ 10.000,00; centavos; + ganho, − perda) =="
  IO.println "perfil | IBS/CBS 2026 | caixa pendente | sem art.379 | com 379 (bruta) | com 379 (pago)"
  for s in vendas do
    IO.println s!"{nomePerfil s.pf} | {if s.disp then "dispensado" else "compensado"} | {s.caixaPendente} | {liquido false .bruta s} | {liquido true .bruta s} | {liquido true .pago s}"

#eval show IO Unit from do
  let mut n := 0
  let mut perdaSem := 0
  let mut ganhoCom := 0
  let mut neutroCom := 0
  let mut perdaCom := 0
  for s in vendas do
    for l in [Leitura.bruta, .pago] do
      n := n + 1
      if liquido false l s < 0 then perdaSem := perdaSem + 1
      let c := liquido true l s
      if c > 0 then ganhoCom := ganhoCom + 1
      else if c < 0 then perdaCom := perdaCom + 1
      else neutroCom := neutroCom + 1
  IO.println s!"combinações: {n}; com perda sem art. 379: {perdaSem}; com art. 379: ganho {ganhoCom}, neutro {neutroCom}, perda {perdaCom}"

#eval show IO Unit from do
  IO.println "== B. Crédito do art. 379 só contra CBS e em 5 anos =="
  let credito := 92500
  for (nome, debs) in [("CBS ≥ crédito em 3 meses", [40000, 40000, 40000]), ("CBS insuficiente em 60 meses", List.replicate 60 1000),
                       ("sem CBS (isento/alíquota zero)", List.replicate 60 0)] do
    IO.println s!"  {nome}: usado {usoCbs credito debs}, perdido {perdaPrazo credito debs}"

def itensEstoque : List (String × Item) :=
  [ ("revenda nac. de NC", itemRev .nc 1000000), ("revenda nac. de CUM", itemRev .cum 1000000),
    ("revenda nac. de Simples", itemRev .simples 1000000), ("alíq. zero/isento", itemRev .zeroOuIsento 1000000),
    ("importado (PIS/COF-Imp pago = 9,25%, ilustrativo)", ⟨1000000, .nc, .revenda, true, true, 92500⟩),
    ("imobilizado", ⟨1000000, .nc, .imobilizado, true, false, 0⟩),
    ("bem usado", ⟨1000000, .nc, .revenda, false, false, 0⟩) ]

def empresasEstoque : List (String × Empresa) :=
  [ ("CUM regular", ⟨.cumulativo, true, 0, false⟩), ("NC sem receita cum.", ⟨.naoCumulativo, true, 0, false⟩),
    ("NC com 30% cum.", ⟨.naoCumulativo, true, 3000, false⟩), ("Simples migrando", ⟨.cumulativo, true, 0, true⟩),
    ("não regular (Simples)", ⟨.cumulativo, false, 0, false⟩) ]

#eval show IO Unit from do
  IO.println "== C. Estoque de abertura 01/01/2027, custo R$ 10.000,00 (centavos): presumido | excedente sobre embutido (Simples=150bps) | dif. paridade NC =="
  for (en, e) in empresasEstoque do
    for (inome, it) in itensEstoque do
      IO.println s!"  {en} | {inome}: {presumido381 e it} | {excedenteSobreEmbutido 150 e it} | {diferencaParidade e it}"

#eval show IO Unit from do
  IO.println "== D. Parcelas (art. 381, § 4º) =="
  let c := presumido381 empCum (itemRev .cum 1000001)
  IO.println s!"  crédito {c}, parcela {parcela12 c}, resíduo não distribuído {residuo12 c}"
  for m in [3, 6, 7] do
    IO.println s!"  apropriação em {m}/2027: crédito no prazo = {creditoNoPrazo m c}"
  let parc := parcela12 c
  for (nome, debs) in [("CBS alto todo mês", List.replicate 12 100000), ("CBS zero em 6 meses, depois alto", List.replicate 6 0 ++ List.replicate 6 100000),
                       ("CBS baixo", List.replicate 12 2000)] do
    IO.println s!"  {nome}: perde parcela = {usoPerde parc debs}, acumula = {usoAcumula parc debs}, teto = {c}"

#eval show IO Unit from do
  IO.println "== E. Devolução de bens do estoque de abertura (crédito 92.500; estorno proporcional; retenção sob 'cortar') =="
  for (usadas, nome) in [(0, "antes de usar"), (46250, "metade usada"), (92500, "tudo usado")] do
    for bps in [2500, 5000, 10000] do
      IO.println s!"  {nome}, devolução {bps} bps: estorno {estornoEstoque 92500 bps}; debitar retém {retencaoDebitar 92500 usadas bps}; cortar retém {retencaoCortar 92500 usadas bps}"

#eval show IO Unit from do
  IO.println "== F. Parcelados 1/48 (art. 380) e exposição do comprador NC =="
  let c := credito48 4800000
  IO.println s!"  imobilizado R$ 48.000: crédito {c}, parcela {parcela48 c}, resíduo {c - 48 * parcela48 c}"
  for m in [0, 12, 30, 48] do
    IO.println s!"  {m} apropriadas: remanescente {remanescente48 c m}, perde se alienado {perdaAlienacao c m true}"
  IO.println s!"  cumulativo com o mesmo imobilizado: presumido {presumido381 empCum ⟨4800000, .nc, .imobilizado, true, false, 0⟩}"
  for pf in perfis do
    IO.println s!"  comprador {nomePerfil pf} devolve compra de R$ 10.000 em 2027: crédito retido sem estorno {exposicaoComprador pf vendaV}"

/-- Busca cruzada: cada combinação de (venda 2026) × (leitura) × (origem do estoque) × (devolução do
estoque) × (comprador) cai em alguma categoria de achado. -/
def achados : List String := Id.run do
  let mut out : List String := []
  for s in vendas do
    for l in [Leitura.bruta, .pago] do
      let g := liquido true l s
      if g > 0 then out := out ++ [s!"ganho {nomePerfil s.pf} {if s.disp then "disp" else "comp"} cx={s.caixaPendente} {nomeLeitura l}"]
      if g < 0 then out := out ++ [s!"perda {nomePerfil s.pf} {if s.disp then "disp" else "comp"} cx={s.caixaPendente} {nomeLeitura l}"]
  return out

#eval show IO Unit from do
  IO.println s!"achados com art. 379 (ganho/perda): {achados.length}"
  for a in achados do IO.println s!"  {a}"

end BrTaxChecks.TransicaoPisCofins
