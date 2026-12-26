import BrTaxChecks.NaoCumulatividade
import BrTaxChecks.CreditoPresumido
import BrTaxChecks.Transicao
import BrTaxChecks.TransicaoPisCofins
import BrTaxChecks.SplitPayment

namespace BrTaxChecks.TeoremasBrechas

/-!
Etapa 3: teoremas universais sobre as brechas encontradas na Etapa 2.

Cada teorema é quantificado sobre o valor `V` da operação (em centavos) e não usa `sorry`.
Como a aritmética do modelo é inteira e truncada, uma conclusão estrita (`> 0`) só vale a partir de um
piso de `V`; abaixo dele o efeito é absorvido pelo truncamento (menos de um centavo). Cada piso está
no enunciado. As conclusões não estritas valem para todo `V`.

Os teoremas descrevem o modelo (`Transicao`, `CreditoPresumido`, `SplitPayment`). Que o modelo
reproduza a lei é premissa dos módulos anteriores; as premissas normativas adicionais deste arquivo
estão marcadas como `def` com o dispositivo citado.

Cobertura do corpus: os arts. 499–541 da LC 214 (`lcp214_arts_499_541.txt`) e a Seção X (art. 39 e 40,
"Do Ressarcimento", em `lcp214_secao_x.txt`) foram lidos. Os arts. 499–541 só alteram outras leis (FAT, LC 87,
LC 116, Leis 9.430, 10.637, 10.833, 11.033, LC 123 etc.) e não trazem regra sobre devolução de operação de
2026 ocorrida em 2027, estorno de crédito presumido, saldo credor de PIS/COFINS/ICMS nem retenção de split
payment. A omissão que sustenta os Teoremas 2 e 4 foi confirmada nesses dispositivos. O Teorema 1 foi
revisto: os arts. 378 a 383 da LC 214 e os arts. 602 a 613 do Decreto 12.955 (`data/ast_json/nodes/`) regulam a
devolução em 2027 de venda de 2026 (art. 379) e não haviam sido lidos (seção `T1 revisto`). O art. 39 não
fecha a brecha do Teorema 2 nem a do Teorema 4, mas fixa as condições em que ela se atenua (seção
`Ressarcimento` abaixo).

Os arts. 29, 36 e 45 da LC 214 (`lcp214_arts_29_36_45.txt`) e os dispositivos correlatos do Decreto 12.955
(`dec12955_saldo_recuperar_refs.txt`) também foram lidos. Os arts. 378 a 385 e os arts. 602 a 613 do Decreto
foram lidos na revisão do Teorema 1 (arts. 384 e 385 tratam só de benefícios onerosos de ICMS). O art. 45, § 3º,
enquadra o excedente do S6 como saldo a recuperar (seção `S6 sob os arts. 29, 36 e 45`).
-/

/-! ## Teorema 1: virada dez/2026 → jan/2027 (EC 132, art. 2º, § 4º; LC 214, arts. 542–544)

Venda em dez/2026 e devolução integral em jan/2027, sob a política `original` (estorno proporcional
ao débito original, art. 47, §§ 8º e 12). O PIS/COFINS foi extinto em 1º/1/2027 (art. 542), então o
caixa pago em 2026 não tem estorno. Com IBS/CBS dispensado em 2026 (art. 348, § 1º), o estorno de
IBS/CBS em 2027 não tem caixa correspondente.

Arts. 499–541 (conferidos): nenhum prevê ultratividade do PIS/COFINS, restituição do PIS/COFINS pago
em 2026 nem limite do estorno de IBS/CBS ao caixa recolhido. Os arts. 507, 509, 537–539 só mexem em
dispositivos específicos das Leis 10.637, 10.833 e 9.718 (retenção de CSLL, etanol), o art. 511 trata do
Reporto, e o art. 517 (LC 123) disciplina o Simples Nacional (opção pelo regime regular, crédito do adquirente,
split) sem regra de saldo credor ou de devolução.

REVISÃO (módulo `TransicaoPisCofins`): o art. 379 da LC 214 (Decreto 12.955, art. 603) dá ao vendedor, na devolução
recebida a partir de 1º/1/2027 de venda anterior, crédito de CBS igual ao PIS/COFINS que "tenha incidido",
só compensável com CBS (sem ressarcimento nem outros tributos) e extinto em 5 anos (art. 383). Os teoremas
`t1_*` abaixo continuam verdadeiros, mas descrevem o cenário SEM o art. 379 (modelo `Transicao`). Com o art. 379
a perda de PIS/COFINS some, e o resultado passa a depender da leitura de "incidido" e do regime de caixa
(seção `T1 revisto`, teoremas `t1r_*`). A premissa "nada neutraliza" deixou de valer. -/

section Transicao

open BrTaxChecks.Transicao

/-- Cenário SEM art. 379. Em jan/2027 não há regra de estorno de PIS/COFINS: o estorno é nulo para qualquer valor. -/
theorem t1_estorno_pis_cofins_nulo (V bps : Nat) :
    estornoOriginal {} .pisCofins 2026 2027 V bps = 0 := by
  simp [estornoOriginal, vivo, pisCofinsVigente]

/-- Caixa de PIS/COFINS na venda de dez/2026 com compensação (art. 348): 9,25% menos o IBS/CBS compensado. -/
theorem t1_caixa_pis_cofins_compensado (V : Nat) :
    caixa {} 2026 V false .pisCofins = V * 925 / 10000 - (V * 90 / 10000 + V * 10 / 10000) := by
  simp [caixa, debito, aliq, pisCofinsBps, cbsBps, ibsBps, compensaPisCofins, pisCofinsVigente,
    Params.pisCofinsBps]

/-- Perda (caixa de PIS/COFINS sem estorno), para qualquer valor, com compensação. -/
theorem t1_perda_compensado (V : Nat) :
    (avaliar {} 2026 false V 10000).perdaOrig
      = V * 925 / 10000 - (V * 90 / 10000 + V * 10 / 10000) := by
  simp [avaliar, somaDeltas, todosTributos, estorno, estornoOriginal, vivo, caixa, debito, aliq,
    pisCofinsBps, cbsBps, ibsBps, icmsIssBps, icmsDecimos, compensaPisCofins, pisCofinsVigente,
    cbsVigente, ibsVigente, icmsIssVigente, NaoCumulatividade.devolucaoProporcional]
  split <;> simp <;> omega

/-- Com IBS/CBS dispensado em 2026 (art. 348, § 1º): perda do PIS/COFINS pago (9,25%) e ganho do
estorno de IBS/CBS sem caixa correspondente. -/
theorem t1_perda_ganho_dispensado (V : Nat) :
    (avaliar {} 2026 true V 10000).perdaOrig = V * 925 / 10000 ∧
    (avaliar {} 2026 true V 10000).ganhoOrig = V * 90 / 10000 + V * 10 / 10000 := by
  have h1 : ¬ ((V : Int) * 10 / 10000 < 0) := by omega
  have h2 : ¬ ((V : Int) * 90 / 10000 < 0) := by omega
  have n1 : ((V : Int) * 10 / 10000).natAbs = V * 10 / 10000 := by omega
  have n2 : ((V : Int) * 90 / 10000).natAbs = V * 90 / 10000 := by omega
  have n3 : ((V : Int) * 925 / 10000).natAbs = V * 925 / 10000 := by omega
  by_cases hx : V * 925 / 10000 = 0
  · have h3 : ¬ (-((V : Int) * 925 / 10000) < 0) := by omega
    refine ⟨?_, ?_⟩ <;>
    simp [avaliar, somaDeltas, todosTributos, estorno, estornoOriginal, vivo, caixa, debito, aliq,
      pisCofinsBps, cbsBps, ibsBps, icmsIssBps, icmsDecimos, compensaPisCofins, pisCofinsVigente,
      cbsVigente, ibsVigente, icmsIssVigente, NaoCumulatividade.devolucaoProporcional,
      h1, h2, h3, n1, n2, n3, hx]
  · have h3 : (-((V : Int) * 925 / 10000) < 0) := by omega
    refine ⟨?_, ?_⟩ <;>
    simp [avaliar, somaDeltas, todosTributos, estorno, estornoOriginal, vivo, caixa, debito, aliq,
      pisCofinsBps, cbsBps, ibsBps, icmsIssBps, icmsDecimos, compensaPisCofins, pisCofinsVigente,
      cbsVigente, ibsVigente, icmsIssVigente, NaoCumulatividade.devolucaoProporcional,
      h1, h2, h3, n1, n2, n3, hx]

/-- Com compensação não há estorno sem caixa: o ganho é nulo. -/
theorem t1_sem_ganho_compensado (V : Nat) : (avaliar {} 2026 false V 10000).ganhoOrig = 0 := by
  simp [avaliar, somaDeltas, todosTributos, estorno, estornoOriginal, vivo, caixa, debito, aliq,
    pisCofinsBps, cbsBps, ibsBps, icmsIssBps, icmsDecimos, compensaPisCofins, pisCofinsVigente,
    cbsVigente, ibsVigente, icmsIssVigente, NaoCumulatividade.devolucaoProporcional]
  split <;> simp <;> omega

/-- Piso a partir do qual a perda é de pelo menos um centavo (compensado). -/
theorem t1_perda_positiva (V : Nat) (h : 13 ≤ V) : 0 < (avaliar {} 2026 false V 10000).perdaOrig := by
  rw [t1_perda_compensado]; omega

/-- Piso a partir do qual o ganho sem caixa é de pelo menos um centavo (dispensado). -/
theorem t1_ganho_positivo (V : Nat) (h : 112 ≤ V) : 0 < (avaliar {} 2026 true V 10000).ganhoOrig := by
  rw [(t1_perda_ganho_dispensado V).2]; omega

/-- Instância de R$ 10.000,00 (cenário sem art. 379): perda de R$ 825,00 (compensado) ou R$ 925,00 (dispensado)
e ganho de R$ 100,00 (dispensado), como na Etapa 2 (§ 3.1). -/
theorem t1_valores_10000 :
    (avaliar {} 2026 false 1000000 10000).perdaOrig = 82500 ∧
    (avaliar {} 2026 true 1000000 10000).perdaOrig = 92500 ∧
    (avaliar {} 2026 true 1000000 10000).ganhoOrig = 10000 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [t1_perda_compensado]
  · rw [(t1_perda_ganho_dispensado _).1]
  · rw [(t1_perda_ganho_dispensado _).2]

/-! ### T1 revisto: art. 379 da LC 214 (devolução em 2027 de venda de 2026)

Fonte: `LCP214:art.379`, `art.379:par.unico`, `art.383`, `art.378`; `DEC12955:art.603`; revogação da Lei 9.718
(arts. 2º a 8º-B) pelo art. 542, X, com efeitos de 1º/1/2027 (art. 544, III). Valem para os dois regimes
(`Perfil.naoCumulativo`, 9,25%; `Perfil.cumulativo`, 3,65%) e para qualquer valor `V`. -/

section T1Revisto

open TransicaoPisCofins

/-- Literal. Com o art. 379 e IBS/CBS dispensado em 2026, a perda de PIS/COFINS some, mas o estorno de teste
de 2027 continua sem caixa: sobra `kTeste V` (1% de `V`) nos dois regimes e nas duas leituras de "incidido". -/
theorem t1r_dispensado (pf : Perfil) (V : Nat) (l : Leitura) :
    liquido true l ⟨pf, true, false, V⟩ = (kTeste V : Int) :=
  t1b_com379_dispensado pf V l

/-- Dependente de interpretação ("tenham incidido"). Com compensação (art. 348): se "incidido" é o débito
bruto de PIS/COFINS, o IBS/CBS de teste já compensado volta duas vezes e sobra `kTeste V`; se é o valor
efetivamente pago, o resultado é exatamente zero. -/
theorem t1r_compensado (pf : Perfil) (V : Nat) :
    liquido true .bruta ⟨pf, false, false, V⟩ = (kTeste V : Int) ∧
    liquido true .pago ⟨pf, false, false, V⟩ = 0 :=
  ⟨t1b_com379_bruta_compensado pf V, t1b_com379_pago_compensado pf V⟩

/-- Dependente de interpretação, regime cumulativo com regime de caixa (art. 408, § 3º). Se a devolução vem
antes do recebimento, nada de PIS/COFINS foi pago. Na leitura "incidido = fato gerador por competência"
(art. 408, § 3º, I), o crédito do art. 379 é todo ganho (pelo menos 3,65% de `V`). -/
theorem t1r_caixa_pendente (pf : Perfil) (disp : Bool) (V : Nat) :
    (pcDebito pf V : Int) ≤ liquido true .bruta ⟨pf, disp, true, V⟩ :=
  t1b_caixa_pendente_bruta pf disp V

/-- Literal. Perdas remanescentes: o crédito é só de CBS e extingue-se em 5 anos (art. 379, parágrafo único;
art. 383). Sem débito de CBS em 60 meses, todo o crédito se perde. -/
theorem t1r_perda_sem_cbs (c : Nat) (d : List Nat) (h : (d.take 60).sum = 0) :
    perdaPrazo c d = c :=
  perda_total_sem_cbs c d h

/-- Piso: com `V ≥ 112` o ganho residual de teste é de pelo menos um centavo. -/
theorem t1r_dispensado_positivo (pf : Perfil) (V : Nat) (h : 112 ≤ V) :
    0 < liquido true .bruta ⟨pf, true, false, V⟩ := by
  rw [t1r_dispensado]
  simp only [kTeste]
  omega

/-- Sem dispositivo no corpus: o comprador não cumulativo que devolve em 2027 compra de 2026 mantém o
crédito de 9,25% (não há regra de estorno nos arts. 378 a 383). Com o art. 379 do vendedor, o mesmo valor é
creditado duas vezes. -/
theorem t1r_comprador_nc (V : Nat) :
    exposicaoComprador .naoCumulativo V = V * 925 / 10000 :=
  exposicao_comprador_nc V

end T1Revisto

end Transicao

/-! ## Teorema 2: ordem do art. 53 × crédito presumido (arts. 168 e 171)

Se o presumido dedutível (sem ressarcimento) absorve o débito do período 1, o crédito financeiro é
liberado para ressarcimento. Se o presumido é estornado depois (devolução ou perda), o ressarcimento já
pago perde o lastro. -/

section Presumido

open BrTaxChecks.CreditoPresumido

/-- Núcleo aritmético: com `cp ≤ d` (o presumido cabe no débito) e estorno `e ≤ cp`, o ressarcimento do
período 1 que deixa de ter lastro é `min e (capRess cf cp d)`. -/
theorem t2_ressarcimento_sem_lastro (cf cp e d : Nat) (hcp : cp ≤ d) (he : e ≤ cp) :
    capRess cf cp d - capRess cf (cp - e) d = min e (capRess cf cp d) := by
  unfold capRess; omega

/-- Se há estorno e há ressarcimento liberado no período 1, o ressarcimento sem lastro é positivo. -/
theorem t2_sem_lastro_positivo (cf cp e d : Nat) (hcp : cp ≤ d) (he : e ≤ cp)
    (he0 : 0 < e) (hr : 0 < capRess cf cp d) :
    0 < capRess cf cp d - capRess cf (cp - e) d := by
  rw [t2_ressarcimento_sem_lastro cf cp e d hcp he]
  omega

/-- Apurar o estorno antes de liberar o ressarcimento elimina o descompasso: o limite posterior ao estorno
nunca excede o limite do período 1. -/
theorem t2_limite_pos_estorno_le (cf cp e d : Nat) : capRess cf (cp - e) d ≤ capRess cf cp d := by
  unfold capRess; omega

/-- Cenário da Etapa 2 (§ 3.2): bem usado (art. 171), adquirente comercial, insumos tributados de 50% do
valor, devolução de compra de 100% no período seguinte. -/
def cenUsado (V : Nat) : Cenario :=
  { tipo := .comercial, fonte := .usado, valor := V, p := ⟨1770, 880⟩, pNovo := ⟨1770, 880⟩
    insumoBps := 5000, margem := 0, destino := .tributada, sb := 0
    evento := .devolucaoCompra 10000, destino3 := .tributada }

/-- Para qualquer valor, o ressarcimento do período 1 sem lastro é todo o crédito financeiro (IBS). -/
theorem t2_usado_ibs (V : Nat) :
    (fluxo (cenUsado V) .ibs).posterior = (V * 5000 / 10000) * 1770 / 10000 := by
  simp [fluxo, cenUsado, elegivel, presumidoDe, ressarcivel, mulBps, anulBps, dCompra, dPerda,
    dVenda, Par.get, aliq, capRess]
  omega

/-- Idem para a CBS. -/
theorem t2_usado_cbs (V : Nat) :
    (fluxo (cenUsado V) .cbs).posterior = (V * 5000 / 10000) * 880 / 10000 := by
  simp [fluxo, cenUsado, elegivel, presumidoDe, ressarcivel, mulBps, anulBps, dCompra, dPerda,
    dVenda, Par.get, aliq, capRess]
  omega

/-- Piso: com `V ≥ 12` o ressarcimento sem lastro de IBS é de pelo menos um centavo. -/
theorem t2_usado_ibs_positivo (V : Nat) (h : 12 ≤ V) : 0 < (fluxo (cenUsado V) .ibs).posterior := by
  rw [t2_usado_ibs]; omega

/-- Instância R$ 999,99: IBS R$ 88,49 + CBS R$ 43,99 = R$ 132,48 sem lastro (Etapa 2, § 3.2). -/
theorem t2_instancia_99999 :
    (fluxo (cenUsado 99999) .ibs).posterior + (fluxo (cenUsado 99999) .cbs).posterior = 13248 := by
  rw [t2_usado_ibs, t2_usado_cbs]

end Presumido

/-! ## Teorema 3: estorno do presumido 2032 → 2033 (art. 168, § 4º; art. 170, § 2º)

O percentual do presumido muda por ano. Se a devolução de 2033 é estornada pelo percentual de 2033,
o estorno deixa de ser proporcional ao crédito apropriado em 2032. -/

section Estorno

open BrTaxChecks.CreditoPresumido

/-- A quantia `V * p / 10000` é monótona no percentual. -/
theorem t3_mulBps_mono (V p q : Nat) (h : p ≤ q) : mulBps V p ≤ mulBps V q := by
  unfold mulBps
  have := Nat.mul_le_mul_left V h
  omega

/-- Com percentual estritamente maior e `V * (q - p) ≥ 10000`, o resultado cresce pelo menos um centavo. -/
theorem t3_mulBps_estrito (V p q : Nat) (h : p ≤ q) (hv : 10000 ≤ V * (q - p)) :
    mulBps V p < mulBps V q := by
  unfold mulBps
  have h1 : V * q = V * p + V * (q - p) := by
    rw [← Nat.mul_add]; congr 1; omega
  omega

/-- Resíduos (art. 170), agroindústria, IBS 5,20% (2032) → 13,00% (2033), devolução de compra de 100%. -/
def cenResiduos (V : Nat) : Cenario :=
  { tipo := .agroindustria, fonte := .residuos, valor := V, p := ⟨520, 700⟩, pNovo := ⟨1300, 700⟩
    insumoBps := 0, margem := 0, destino := .tributada, sb := 0
    evento := .devolucaoCompra 10000, destino3 := .tributada }

theorem t3_residuos_valores (V : Nat) :
    (fluxo (cenResiduos V) .ibs).cpNet = V * 520 / 10000 ∧
    (fluxo (cenResiduos V) .ibs).estorno = V * 520 / 10000 ∧
    (fluxo (cenResiduos V) .ibs).estornoRecalc = V * 1300 / 10000 := by
  simp [fluxo, cenResiduos, elegivel, presumidoDe, mulBps, anulBps, dCompra, dPerda, Par.get, aliq]

/-- O estorno proporcional (regra do modelo) é exatamente o crédito apropriado. -/
theorem t3_proporcional_igual_apropriado (V : Nat) :
    (fluxo (cenResiduos V) .ibs).estorno = (fluxo (cenResiduos V) .ibs).cpNet := by
  obtain ⟨h1, h2, _⟩ := t3_residuos_valores V
  rw [h1, h2]

/-- Estorno recalculado pelo percentual de 2033 nunca fica abaixo do crédito apropriado em 2032 e o excede
em `V * 1300 / 10000 - V * 520 / 10000` centavos. Vale para todo `V`. -/
theorem t3_recalculado_excede (V : Nat) :
    (fluxo (cenResiduos V) .ibs).cpNet ≤ (fluxo (cenResiduos V) .ibs).estornoRecalc ∧
    (fluxo (cenResiduos V) .ibs).estornoRecalc - (fluxo (cenResiduos V) .ibs).cpNet
      = V * 1300 / 10000 - V * 520 / 10000 := by
  obtain ⟨h1, _, h3⟩ := t3_residuos_valores V
  rw [h1, h3]
  exact ⟨by omega, rfl⟩

/-- Piso: com `V ≥ 13` o estorno recalculado excede o crédito apropriado em pelo menos um centavo. -/
theorem t3_recalculado_excede_estrito (V : Nat) (h : 13 ≤ V) :
    (fluxo (cenResiduos V) .ibs).cpNet < (fluxo (cenResiduos V) .ibs).estornoRecalc := by
  obtain ⟨h1, _, h3⟩ := t3_residuos_valores V
  rw [h1, h3]; omega

/-- Instância da Etapa 2 (§ 3.3): R$ 999,99 → apropriado R$ 51,99, estorno recalculado R$ 129,99. -/
theorem t3_instancia_99999 :
    (fluxo (cenResiduos 99999) .ibs).cpNet = 5199 ∧
    (fluxo (cenResiduos 99999) .ibs).estornoRecalc = 12999 := by
  obtain ⟨h1, _, h3⟩ := t3_residuos_valores 99999
  rw [h1, h3]; exact ⟨rfl, rfl⟩

/-- Sentido inverso: se o percentual de 2033 fosse menor, o estorno recalculado ficaria abaixo do
crédito apropriado (o contribuinte reteria crédito sem tributo). O efeito segue o sinal da variação. -/
def cenResiduosQueda (V : Nat) : Cenario :=
  { cenResiduos V with p := ⟨1300, 700⟩, pNovo := ⟨520, 700⟩ }

theorem t3_queda_estorno_menor (V : Nat) :
    (fluxo (cenResiduosQueda V) .ibs).estornoRecalc ≤ (fluxo (cenResiduosQueda V) .ibs).cpNet := by
  simp [fluxo, cenResiduosQueda, cenResiduos, elegivel, presumidoDe, mulBps, anulBps, dCompra,
    dPerda, Par.get, aliq]
  omega

/-- Produtor rural (art. 168, § 4º): IBS 3,00% → 5,00%, presumido sobre o valor líquido. -/
def cenRural (V : Nat) : Cenario :=
  { tipo := .comercial, fonte := .produtorRural, valor := V, p := ⟨300, 200⟩, pNovo := ⟨500, 350⟩
    insumoBps := 0, margem := 0, destino := .tributada, sb := 0
    evento := .devolucaoCompra 10000, destino3 := .tributada }

theorem t3_rural_valores (V : Nat) :
    (fluxo (cenRural V) .ibs).cpNet = V * 300 / 10300 ∧
    (fluxo (cenRural V) .ibs).estornoRecalc = V * 500 / 10500 := by
  simp [fluxo, cenRural, elegivel, presumidoDe, NaoCumulatividade.presumidoLiquido, mulBps, anulBps, dCompra, dPerda,
    Par.get, aliq]

/-- Produtor rural: o estorno recalculado excede o apropriado a partir de `V ≥ 60`. -/
theorem t3_rural_excede (V : Nat) (h : 60 ≤ V) :
    (fluxo (cenRural V) .ibs).cpNet < (fluxo (cenRural V) .ibs).estornoRecalc := by
  obtain ⟨h1, h2⟩ := t3_rural_valores V
  rw [h1, h2]; omega

end Estorno

/-! ## Seção X (arts. 39 e 40): ressarcimento

O art. 53, § 1º remete o ressarcimento à Seção X. O art. 39 dá prazo de apreciação (§ 3º), pagamento em 15
dias se a administração se omitir (§ 4º), fiscalização suspensiva de até 360 dias (§§ 5º–7º), fiscalização
posterior dos créditos ressarcidos (§ 8º) e correção pela Selic em duas hipóteses: pagamento a partir do
1º dia do 2º mês seguinte ao do pedido (§ 9º) e descumprimento dos prazos (§ 11). O art. 53, § 2º veda
correção "sem prejuízo" desses juros. Nenhum desses dispositivos manda reabrir o ressarcimento por estorno
posterior (Teorema 2) nem cria via de devolução do valor retido no split (Teorema 4). Eles fixam só as
condições abaixo, em que o efeito se atenua. -/

section Ressarcimento

open BrTaxChecks.CreditoPresumido

/-- Faixas de prazo de apreciação do art. 39, § 3º. -/
inductive FaixaPrazo where
  | conformidade  -- inciso I: 30 dias
  | art40         -- inciso II: 60 dias
  | demais        -- inciso III: 180 dias
  deriving DecidableEq, Repr

def prazoApreciacao : FaixaPrazo → Nat
  | .conformidade => 30
  | .art40 => 60
  | .demais => 180

/-- Prazo máximo de pagamento sem fiscalização: apreciação mais os 15 dias do § 4º. -/
def prazoMaxPagamento (f : FaixaPrazo) : Nat := prazoApreciacao f + 15

theorem prazo_max_valores :
    prazoMaxPagamento .conformidade = 45 ∧ prazoMaxPagamento .art40 = 75 ∧
    prazoMaxPagamento .demais = 195 := by
  decide

/-- Art. 39, § 9º, em meses corridos: há correção pela Selic só se o pagamento ocorre a partir do
1º dia do 2º mês seguinte ao do pedido. (A hipótese do § 11, descumprimento de prazo, não é modelada.) -/
def correcaoSelic (mesPedido mesPagamento : Nat) : Bool := decide (mesPedido + 2 ≤ mesPagamento)

theorem correcao_selic_iff (a b : Nat) : correcaoSelic a b = true ↔ a + 2 ≤ b := by
  unfold correcaoSelic; simp

/-- Pagamento no mês do pedido ou no seguinte não é corrigido: o valor volta nominal (art. 53, § 2º). -/
theorem sem_correcao_ate_mes_seguinte (a b : Nat) (h : b ≤ a + 1) : correcaoSelic a b = false := by
  unfold correcaoSelic; rw [decide_eq_false_iff_not]; omega

/-- Ressarcimento pago no período 1, conforme o estorno do presumido (período 2) tenha sido apurado antes
ou depois do pagamento (art. 39, §§ 3º a 8º). -/
def ressarcimentoPago (cf cp e d : Nat) (estornoAntes : Bool) : Nat :=
  if estornoAntes then capRess cf (cp - e) d else capRess cf cp d

/-- Ressarcimento que fica sem lastro depois do estorno. -/
def semLastro (cf cp e d : Nat) (estornoAntes : Bool) : Nat :=
  ressarcimentoPago cf cp e d estornoAntes - capRess cf (cp - e) d

/-- Teorema 2, condição em que a brecha desaparece: se o estorno é apurado antes do pagamento (dentro do
prazo do § 3º ou da fiscalização dos §§ 5º a 7º), nada fica sem lastro. -/
theorem t2_art39_fecha_se_estorno_antes (cf cp e d : Nat) : semLastro cf cp e d true = 0 := by
  simp [semLastro, ressarcimentoPago]

/-- Teorema 2, condição em que a brecha persiste: pago o ressarcimento antes do estorno, o art. 39, § 8º
só preserva a fiscalização posterior, sem regra que reabra a apuração. O valor sem lastro é o mesmo do
`t2_ressarcimento_sem_lastro`. -/
theorem t2_art39_persiste_se_estorno_depois (cf cp e d : Nat) (hcp : cp ≤ d) (he : e ≤ cp) :
    semLastro cf cp e d false = min e (capRess cf cp d) := by
  simp only [semLastro, ressarcimentoPago, Bool.false_eq_true, if_false]
  exact t2_ressarcimento_sem_lastro cf cp e d hcp he

theorem t2_art39_persiste_positivo (cf cp e d : Nat) (hcp : cp ≤ d) (he : e ≤ cp)
    (he0 : 0 < e) (hr : 0 < capRess cf cp d) : 0 < semLastro cf cp e d false := by
  rw [t2_art39_persiste_se_estorno_depois cf cp e d hcp he]
  omega

/-- Caixa líquido do fornecedor com saldo credor `S` e débito `D` retido no split, depois de pedir e receber o
ressarcimento integral de `S` (art. 39, caput). -/
def caixaLiquidoSplit (S D : Nat) : Int := (S : Int) - D

/-- Referência (art. 53, II): compensa `D` e pede o ressarcimento do saldo remanescente `S - D`. -/
def caixaLiquidoReferencia (S D : Nat) : Int := ((S - D : Nat) : Int)

/-- Teorema 4, condição em que a perda nominal desaparece: com `S ≥ D` e ressarcimento integral pago, o
caixa líquido é o mesmo da compensação. Fica o custo do tempo (`prazoMaxPagamento`) e, sem correção
(`correcaoSelic = false`), o custo financeiro. -/
theorem t4_art39_neutraliza_nominal (S D : Nat) (h : D ≤ S) :
    caixaLiquidoSplit S D = caixaLiquidoReferencia S D := by
  unfold caixaLiquidoSplit caixaLiquidoReferencia; omega

end Ressarcimento

/-! ## Lemas de apoio para o split payment -/

section Split

open BrTaxChecks.SplitPayment
open BrTaxChecks.NaoCumulatividade (Operacao creditoApropriavel creditoBruto requisitoExtincao
  impostoDestacado anulacaoBps)

theorem soma_eq_sum (l : List Nat) : soma l = l.sum := by
  have key : ∀ (a : Nat) (l : List Nat), l.foldl (· + ·) a = a + l.sum := by
    intro a l
    induction l generalizing a with
    | nil => simp
    | cons x t ih => simp [List.foldl, ih]; omega
  unfold soma
  rw [key]; omega

theorem sum_append' (a b : List Nat) : (a ++ b).sum = a.sum + b.sum := by
  induction a with
  | nil => simp
  | cons x t ih => simp [List.sum_cons, ih]; omega

theorem sum_reverse' (a : List Nat) : a.reverse.sum = a.sum := by
  induction a with
  | nil => simp
  | cons x t ih => simp [List.reverse_cons, sum_append', List.sum_cons, ih]; omega

theorem retem_sequencia (d : Nat) (partes : List Nat) :
    ∀ (ext ret : Nat), ext ≤ d →
      partes.foldl (fun (acc : Nat × Nat) p =>
        let r := retencaoPadrao d acc.1 p
        (acc.1 + r, acc.2 + r)) (ext, ret)
      = (min (ext + partes.sum) d, ret + (min (ext + partes.sum) d - ext)) := by
  induction partes with
  | nil => intro ext ret h; simp; omega
  | cons x t ih =>
    intro ext ret h
    simp only [List.foldl]
    have hr : retencaoPadrao d ext x = min x (d - ext) := rfl
    have h' : ext + retencaoPadrao d ext x ≤ d := by
      rw [hr]; omega
    rw [ih _ _ h']
    simp only [List.sum_cons, hr]
    ext <;> simp <;> omega

/-- Se as partes somam pelo menos o débito, a sequência de retenções do procedimento padrão retém
exatamente o débito (art. 32, § 3º). -/
theorem retem_sequencia_integral (d : Nat) (partes : List Nat) (h : d ≤ partes.sum) :
    retemSequencia d 0 partes = (d, d) := by
  unfold retemSequencia
  rw [retem_sequencia d partes 0 0 (Nat.zero_le _)]
  ext <;> simp <;> omega

theorem sum_floor_le (total s : Nat) (hs : 0 < s) (pesos : List Nat) :
    (pesos.map fun p => total * p / s).sum ≤ total * pesos.sum / s := by
  induction pesos with
  | nil => simp
  | cons p t ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 : total * p / s + total * t.sum / s ≤ (total * p + total * t.sum) / s := by
      rw [Nat.le_div_iff_mul_le hs, Nat.add_mul]
      have a := Nat.div_mul_le_self (total * p) s
      have b := Nat.div_mul_le_self (total * t.sum) s
      omega
    have h2 : total * (p + t.sum) = total * p + total * t.sum := Nat.mul_add _ _ _
    rw [h2]
    omega

/-- Com `fechaResto`, a distribuição proporcional soma exatamente o total. -/
theorem soma_distribuir_fecha (total : Nat) (pesos : List Nat) (hs : 0 < pesos.sum)
    (hne : pesos ≠ []) : soma (distribuir total pesos true) = total := by
  rw [soma_eq_sum]
  unfold distribuir
  have hs' : soma pesos ≠ 0 := by rw [soma_eq_sum]; omega
  simp only [hs', if_false]
  cases hb : (pesos.map fun p => total * p / soma pesos).reverse with
  | nil =>
    exfalso
    have : (pesos.map fun p => total * p / soma pesos) = [] := by
      simpa using hb
    simp at this
    exact hne this
  | cons h resto =>
    have hbase : (pesos.map fun p => total * p / soma pesos) = resto.reverse ++ [h] := by
      have := congrArg List.reverse hb
      simpa using this
    have hle := sum_floor_le total (soma pesos) (by omega) pesos
    rw [← soma_eq_sum pesos, Nat.mul_div_cancel _ (by omega)] at hle
    rw [hbase] at hle
    simp only [sum_append', sum_reverse', List.sum_cons, List.sum_nil] at hle
    simp [soma_eq_sum, sum_append', sum_reverse']
    omega

theorem length_parcelas (v n : Nat) : (parcelas v n).length = n := by
  unfold parcelas
  split
  · simp_all
  · simp; omega

theorem sum_parcelas (v n : Nat) (hn : 0 < n) : (parcelas v n).sum = v := by
  unfold parcelas
  have h1 : n ≠ 0 := by omega
  simp only [h1, if_false]
  rw [sum_append']
  have hr : ∀ (m a : Nat), (List.replicate m a).sum = m * a := by
    intro m a
    induction m with
    | zero => simp
    | succ m ih => simp [List.replicate_succ, List.sum_cons, ih, Nat.succ_mul]; omega
  rw [hr]
  have : (n - 1) * (v / n) ≤ n * (v / n) := Nat.mul_le_mul_right _ (by omega)
  have h2 : n * (v / n) ≤ v := Nat.mul_div_le v n
  simp
  omega

theorem length_distribuir (t : Nat) (pesos : List Nat) (f : Bool) :
    (distribuir t pesos f).length = pesos.length := by
  unfold distribuir
  by_cases hs : soma pesos = 0
  · simp [hs]
  · cases f
    · simp [hs]
    · simp only [hs, if_false]
      cases hb : (pesos.map fun p => t * p / soma pesos).reverse with
      | nil =>
        have := congrArg List.length hb
        simp at this
        simp [this]
      | cons h resto =>
        have := congrArg List.length hb
        simp at this
        simp [this]

/-- Todas as parcelas retidas antes do fechamento: o procedimento padrão retém exatamente o débito. -/
theorem retencao_integral_split (V n k : Nat) (hV : 0 < V) (hn : 0 < n) (hk : n ≤ k) :
    retemSequencia (debitoDe V 2650) 0
      ((distribuir (debitoDe V 2650) (parcelas V n) true).take k) = (debitoDe V 2650, debitoDe V 2650) := by
  have hlen : (distribuir (debitoDe V 2650) (parcelas V n) true).length ≤ k := by
    rw [length_distribuir, length_parcelas]; exact hk
  rw [List.take_of_length_le hlen]
  apply retem_sequencia_integral
  have h1 : 0 < (parcelas V n).sum := by rw [sum_parcelas V n hn]; exact hV
  have h2 : parcelas V n ≠ [] := by
    intro h
    have := length_parcelas V n
    rw [h] at this; simp at this; omega
  rw [← soma_eq_sum, soma_distribuir_fecha _ _ h1 h2]
  exact Nat.le_refl _

/-- Cenário S1: fornecedor com saldo credor `S`, débito liquidado integralmente por split padrão
antes do fechamento do período (todas as `n` parcelas), sem débitos de documentos anteriores. -/
def cenSaldo (V n k S : Nat) : Cenario :=
  { valor := V, n := n, k := k, modal := .splitPadrao, credito := S, outros := 0
    splitPrimeiro := false, fechaResto := true }

/-- Decreto 12.955, art. 35, III: o prestador de serviço de pagamento não devolve valores recolhidos a
maior. É premissa normativa do modelo (texto do decreto), não consequência da aritmética. A LC 214,
art. 53, § 2º, veda a correção monetária do saldo credor, "sem prejuízo" dos juros de ressarcimento do
art. 39, §§ 9º e 11 (seção `Ressarcimento`). O ressarcimento do art. 39 é via do Fisco sobre o saldo a
recuperar, não restituição imediata pelo prestador: a premissa continua valendo. -/
def restituicaoImediataPrestador (_retido _debitoRemanescente : Nat) : Nat := 0

/-- Teorema 4 (S1): com saldo credor `S ≥ D`, a retenção retira `D` de caixa na liquidação, a
compensação do art. 53, II não ocorre e o saldo credor permanece integral. O caixa de referência
(apenas compensação) seria zero. -/
theorem t4_retencao_com_saldo_credor (V n k S : Nat) (hV : 0 < V) (hn : 0 < n) (hk : n ≤ k)
    (hS : debitoDe V 2650 ≤ S) :
    (avaliar (cenSaldo V n k S)).retidoPeriodo = debitoDe V 2650 ∧
    (avaliar (cenSaldo V n k S)).compensado = 0 ∧
    (avaliar (cenSaldo V n k S)).retidoPos = 0 ∧
    (avaliar (cenSaldo V n k S)).saldoAPagar = 0 ∧
    (avaliar (cenSaldo V n k S)).creditoFinal = S := by
  have hret := retencao_integral_split V n k hV hn hk
  have hdrop : (distribuir (debitoDe V 2650) (parcelas V n) true).drop k = [] := by
    apply List.drop_eq_nil_of_le
    rw [length_distribuir, length_parcelas]; exact hk
  have hnil : ∀ d e : Nat, retemSequencia d e [] = (e, 0) := fun _ _ => rfl
  have hD : debitoDe V 2650 ≤ S := hS
  simp [avaliar, cenSaldo, hret, hdrop, hnil, compensaPeriodo]

/-- Corolário (S1): o caixa efetivamente retirado do fornecedor é `D`, o caixa de referência é zero
e a restituição imediata prevista é zero: o fornecedor financia `D` ao Fisco enquanto mantém `S ≥ D`
de saldo credor. -/
theorem t4_caixa_preso (V n k S : Nat) (hV : 0 < V) (hn : 0 < n) (hk : n ≤ k)
    (hS : debitoDe V 2650 ≤ S) :
    caixaFornecedor (avaliar (cenSaldo V n k S)) = debitoDe V 2650 ∧
    caixaReferencia (cenSaldo V n k S) = 0 ∧
    caixaFornecedor (avaliar (cenSaldo V n k S))
      - restituicaoImediataPrestador (debitoDe V 2650) 0 = debitoDe V 2650 := by
  obtain ⟨h1, _, h3, h4, _⟩ := t4_retencao_com_saldo_credor V n k S hV hn hk hS
  refine ⟨?_, ?_, ?_⟩
  · unfold caixaFornecedor; rw [h1, h3, h4]; rfl
  · have hD : debitoDe V 2650 ≤ S := hS
    unfold caixaReferencia cenSaldo
    simp only []
    omega
  · unfold caixaFornecedor restituicaoImediataPrestador; rw [h1, h3, h4]; rfl

/-- S1 com a Seção X: o caixa preso é `D` enquanto o ressarcimento não é pago; se o fornecedor pede e recebe o
ressarcimento integral de `S`, o caixa líquido final iguala o da compensação (`t4_art39_neutraliza_nominal`).
A brecha deixa de ser perda nominal e fica como custo de prazo (até `prazoMaxPagamento`) e de correção
(só `correcaoSelic`). -/
theorem t4_com_art39 (V n k S : Nat) (hV : 0 < V) (hn : 0 < n) (hk : n ≤ k)
    (hS : debitoDe V 2650 ≤ S) :
    caixaFornecedor (avaliar (cenSaldo V n k S)) = debitoDe V 2650 ∧
    caixaLiquidoSplit S (debitoDe V 2650) = caixaLiquidoReferencia S (debitoDe V 2650) :=
  ⟨(t4_caixa_preso V n k S hV hn hk hS).1, t4_art39_neutraliza_nominal S _ hS⟩

/-- S6: após a retenção integral, uma devolução de `dBps` (art. 47, § 8º) deixa retido, acima do débito
remanescente, exatamente o estorno proporcional do débito. Não há restituição imediata pelo prestador
(Decreto 12.955, art. 35, III). Pelo art. 45, § 3º, o excedente é valor extinto acima do débito e vira saldo a
recuperar, compensável ou ressarcível (art. 39): ver a seção "S6 sob os arts. 29, 36 e 45" abaixo
(`s6_excesso_recuperado`). Para o Simples Nacional, que não apura pelo art. 45, o art. 21, § 14-A da LC 123
(art. 517) restringe a restituição de pagamento indevido de IBS/CBS (operação sem crédito ao adquirente e
art. 166 do CTN). -/
theorem t4_devolucao_excesso (V n k dBps : Nat) (hV : 0 < V) (hn : 0 < n) (hk : n ≤ k)
    (hd : dBps ≤ 10000) :
    (avaliarDevolucao V 2650 n k dBps true).excesso
      = NaoCumulatividade.devolucaoProporcional (debitoDe V 2650) dBps 10000 := by
  have hret := retencao_integral_split V n k hV hn hk
  have hle := NaoCumulatividade.devolucao_proporcional_le (debitoDe V 2650) dBps 10000 hd
  simp only [avaliarDevolucao]
  rw [hret]
  simp only []
  omega

theorem t4_devolucao_excesso_positivo (V n k dBps : Nat) (hV : 0 < V) (hn : 0 < n) (hk : n ≤ k)
    (hd : dBps ≤ 10000) (hp : 10000 ≤ debitoDe V 2650 * dBps) :
    0 < (avaliarDevolucao V 2650 n k dBps true).excesso := by
  rw [t4_devolucao_excesso V n k dBps hV hn hk hd]
  unfold NaoCumulatividade.devolucaoProporcional
  simp only [show (10000 : Nat) ≠ 0 by decide, if_false]
  omega

/-! ## S6 sob os arts. 29, 36 e 45 da LC 214 (`lcp214_arts_29_36_45.txt`)

Regra lida:
- Art. 45, caput e § 3º: o saldo do período é débitos − créditos (+ ajustes, § 1º); dele se deduzem os
  valores extintos pelas modalidades dos incisos III a V do art. 27 (III é o split payment). Resultado
  positivo é saldo a recolher; negativo é "saldo a recuperar", utilizável para ressarcimento ou compensação
  (§ 3º, II). O art. 45, II, soma ao crédito o saldo a recuperar não usado de períodos anteriores.
- Art. 29, § 1º (LC 227/2026): devolve em 3 dias úteis o pagamento a maior do saldo a recolher, só até o
  montante dos débitos extintos por split (art. 27, III a V) entre o fim do período e o processamento do
  pagamento. Não cobre a retenção ocorrida dentro do período.
- Art. 36, § 3º, II: o excedente do recolhimento feito pelo adquirente é transferido em 3 dias úteis. É
  via do adquirente (art. 27, IV), sem relação com a retenção do split (art. 27, III).
- Decreto 12.955, art. 39 e art. 465: o ressarcimento da CBS é pedido até o último dia útil do mês seguinte; sem
  manifestação de intenção o saldo compensa os débitos do período seguinte desde o 1º dia (art. 39, § 7º); o
  saldo a recuperar remanescente em 31/12/2026 é desconsiderado e não é ressarcido (art. 465).

Conclusão: o excedente de S6 entra no art. 45, § 3º, como valor extinto acima do débito remanescente, e é
saldo a recuperar. Não é restituição automática: o recurso é compensação ou ressarcimento. -/

/-- Art. 45, caput e § 3º: saldo final do período. `outros` é o saldo líquido (débitos − créditos − extintos)
das demais operações; `debito` é o débito da operação após o estorno da devolução; `extinto` é o valor
extinto por split. Positivo: saldo a recolher; negativo: saldo a recuperar. -/
def saldoFinalArt45 (outros : Int) (debito extinto : Nat) : Int := outros + debito - extinto

def saldoARecolher (s : Int) : Nat := s.toNat

def saldoARecuperar (s : Int) : Nat := (-s).toNat

/-- Art. 29, § 1º: devolução do pagamento a maior, limitada aos débitos extintos por split depois do fim do
período (`extintosPos`). -/
def devolucaoArt29P1 (pago aRecolher extintosPos : Nat) : Nat := min (pago - aRecolher) extintosPos

/-- Decreto 12.955, art. 465: o saldo a recuperar remanescente em 31/12/2026 não se aproveita. -/
def saldoPreservado (recuperar : Nat) (remanescenteEm31Dez2026 : Bool) : Nat :=
  if remanescenteEm31Dez2026 then 0 else recuperar

/-- Retenção integral e débito remanescente após a devolução (valores usados pelo art. 45, § 3º). -/
theorem s6_campos (V n k dBps : Nat) (hV : 0 < V) (hn : 0 < n) (hk : n ≤ k) :
    (avaliarDevolucao V 2650 n k dBps true).retido = debitoDe V 2650 ∧
    (avaliarDevolucao V 2650 n k dBps true).debitoApos
      = debitoDe V 2650 - NaoCumulatividade.devolucaoProporcional (debitoDe V 2650) dBps 10000 := by
  have hret := retencao_integral_split V n k hV hn hk
  simp only [avaliarDevolucao]
  rw [hret]
  simp

/-- S6 no art. 45, § 3º: o saldo final do período é o saldo das demais operações menos o excedente. -/
theorem s6_saldo_final (V n k dBps : Nat) (outros : Int) (hV : 0 < V) (hn : 0 < n) (hk : n ≤ k)
    (hd : dBps ≤ 10000) :
    saldoFinalArt45 outros (avaliarDevolucao V 2650 n k dBps true).debitoApos
        (avaliarDevolucao V 2650 n k dBps true).retido
      = outros - (avaliarDevolucao V 2650 n k dBps true).excesso := by
  obtain ⟨h1, h2⟩ := s6_campos V n k dBps hV hn hk
  have h3 := t4_devolucao_excesso V n k dBps hV hn hk hd
  have hle := NaoCumulatividade.devolucao_proporcional_le (debitoDe V 2650) dBps 10000 hd
  unfold saldoFinalArt45
  rw [h1, h2, h3]
  omega

/-- Condição exata de recuperação (S6). Se as demais operações do período têm saldo a recolher `outros ≥ 0`,
o excedente abate esse saldo na própria apuração (art. 45, § 3º, I) e o que sobra é saldo a recuperar
(§ 3º, II). A soma dos dois é o excedente inteiro: não há perda nominal. -/
theorem s6_excesso_recuperado (V n k dBps : Nat) (outros : Int) (hV : 0 < V) (hn : 0 < n) (hk : n ≤ k)
    (hd : dBps ≤ 10000) (ho : 0 ≤ outros) :
    min outros.toNat (avaliarDevolucao V 2650 n k dBps true).excesso
      + saldoARecuperar (saldoFinalArt45 outros (avaliarDevolucao V 2650 n k dBps true).debitoApos
          (avaliarDevolucao V 2650 n k dBps true).retido)
      = (avaliarDevolucao V 2650 n k dBps true).excesso := by
  rw [s6_saldo_final V n k dBps outros hV hn hk hd]
  unfold saldoARecuperar
  omega

/-- Sem outras operações (`outros = 0`), o excedente é integralmente saldo a recuperar. -/
theorem s6_saldo_a_recuperar (V n k dBps : Nat) (hV : 0 < V) (hn : 0 < n) (hk : n ≤ k)
    (hd : dBps ≤ 10000) :
    saldoARecuperar (saldoFinalArt45 0 (avaliarDevolucao V 2650 n k dBps true).debitoApos
        (avaliarDevolucao V 2650 n k dBps true).retido)
      = (avaliarDevolucao V 2650 n k dBps true).excesso := by
  rw [s6_saldo_final V n k dBps 0 hV hn hk hd]
  unfold saldoARecuperar
  omega

/-- Aproveitamento: o saldo a recuperar do S6 é compensável ou ressarcível (art. 45, § 3º, II) salvo se ainda
remanescer em 31/12/2026 (Decreto 12.955, art. 465), caso em que o excedente é perdido. -/
theorem s6_aproveitamento (V n k dBps : Nat) (hV : 0 < V) (hn : 0 < n) (hk : n ≤ k)
    (hd : dBps ≤ 10000) :
    saldoPreservado (saldoARecuperar (saldoFinalArt45 0
        (avaliarDevolucao V 2650 n k dBps true).debitoApos
        (avaliarDevolucao V 2650 n k dBps true).retido)) false
      = (avaliarDevolucao V 2650 n k dBps true).excesso ∧
    saldoPreservado (saldoARecuperar (saldoFinalArt45 0
        (avaliarDevolucao V 2650 n k dBps true).debitoApos
        (avaliarDevolucao V 2650 n k dBps true).retido)) true = 0 := by
  refine ⟨?_, rfl⟩
  simp only [saldoPreservado, Bool.false_eq_true, if_false]
  exact s6_saldo_a_recuperar V n k dBps hV hn hk hd

/-- O art. 29, § 1º, não alcança S6: sem débitos extintos depois do fim do período, nada é devolvido em
3 dias úteis. -/
theorem art29p1_nao_alcanca_s6 (pago aRecolher : Nat) : devolucaoArt29P1 pago aRecolher 0 = 0 := by
  simp [devolucaoArt29P1]

/-- Custo residual: o ressarcimento do saldo a recuperar paga em até `prazoMaxPagamento` dias e só recebe
Selic a partir do 2º mês seguinte ao pedido; o pedido é feito até o último dia útil do mês seguinte ao do
saldo (Decreto 12.955, art. 39, caput). A compensação automática (art. 39, § 7º) não tem correção
(LC 214, art. 53, § 2º). -/
theorem s6_custo_residual (f : FaixaPrazo) (mesSaldo : Nat) :
    prazoMaxPagamento f ≤ 195 ∧ correcaoSelic (mesSaldo + 1) (mesSaldo + 2) = false := by
  refine ⟨?_, ?_⟩
  · cases f <;> decide
  · exact sem_correcao_ate_mes_seguinte _ _ (by omega)

/-! ## Teorema 5: truncamento em parcelas (S5; Decreto 12.955, art. 26, § 4º, II) -/

/-- Divisão inteira de `D` em `N` parcelas: o resíduo é `D % N`, estritamente entre 0 e `N` quando
`N` não divide `D`. Exige `N > 0` (com `N = 0` a divisão inteira do Lean devolve 0). -/
theorem t5_residuo (D N : Nat) (hN : 0 < N) (hnd : ¬ N ∣ D) :
    0 < D - N * (D / N) ∧ D - N * (D / N) < N := by
  have h1 := Nat.div_add_mod D N
  have h2 : D % N < N := Nat.mod_lt D hN
  have h3 : D % N ≠ 0 := fun h => hnd (Nat.dvd_of_mod_eq_zero h)
  omega

/-- Se `N` divide `D` não há resíduo. -/
theorem t5_sem_residuo (D N : Nat) (h : N ∣ D) : D - N * (D / N) = 0 := by
  rw [Nat.mul_div_cancel' h]; omega

theorem soma_replicate_um (N : Nat) : soma (List.replicate N 1) = N := by
  rw [soma_eq_sum]
  induction N with
  | zero => simp
  | succ m ih => simp [List.replicate_succ, List.sum_cons, ih]; omega

/-- No modelo: `N` parcelas iguais sem `fechaResto` retêm `N * (D / N)`. -/
theorem soma_distribuir_iguais (D N : Nat) (hN : 0 < N) :
    soma (distribuir D (List.replicate N 1) false) = N * (D / N) := by
  have hs : soma (List.replicate N 1) = N := soma_replicate_um N
  unfold distribuir
  simp only [hs, show N ≠ 0 by omega, if_false]
  rw [soma_eq_sum]
  have hr : ∀ (m a : Nat), (List.replicate m a).sum = m * a := by
    intro m a
    induction m with
    | zero => simp
    | succ m ih => simp [List.replicate_succ, List.sum_cons, ih, Nat.succ_mul]; omega
  simp only [Bool.false_eq_true, if_false, List.map_replicate, hr, Nat.mul_one]

/-- Resíduo do modelo (`distribuir` sem `fechaResto`): `0 < D - retido < N` quando `N ∤ D`. -/
theorem t5_residuo_modelo (D N : Nat) (hN : 0 < N) (hnd : ¬ N ∣ D) :
    0 < D - soma (distribuir D (List.replicate N 1) false) ∧
    D - soma (distribuir D (List.replicate N 1) false) < N := by
  rw [soma_distribuir_iguais D N hN]
  exact t5_residuo D N hN hnd

/-- A regra de fechar o resto na última parcela (valor integral) elimina o resíduo. -/
theorem t5_fecha_resto (D N : Nat) (hN : 0 < N) :
    soma (distribuir D (List.replicate N 1) true) = D := by
  apply soma_distribuir_fecha
  · rw [← soma_eq_sum, soma_replicate_um]; exact hN
  · intro h
    have := congrArg List.length h
    simp at this; omega

/-- Operação de venda entre contribuintes regulares com o débito extinto ou não. -/
def opSplit (V : Nat) (extinto : Bool) : Operacao :=
  { valorCentavos := V, aliquotaBps := 2650, regimeFornecedor := .regular
    regimeAdquirente := .regular, destinacao := .insumoOuRevenda
    debitoExtinto := extinto, credPresumidoBps := 0 }

theorem opSplit_credito_extinto (V : Nat) : creditoApropriavel (opSplit V true) = debitoDe V 2650 := by
  simp [creditoApropriavel, creditoBruto, opSplit, requisitoExtincao, impostoDestacado,
    anulacaoBps, debitoDe]

/-- Consequência de S5 com a extinção booleana do art. 47, caput: qualquer centavo de resíduo
(`0 < r < N`) faz o débito parecer "não extinto" e o crédito do adquirente cai de `D` a zero,
embora o Fisco tenha retido `D - r`. -/
theorem t5_credito_zera (V N : Nat) (hN : 0 < N) (hnd : ¬ N ∣ debitoDe V 2650) :
    0 < debitoDe V 2650 - soma (distribuir (debitoDe V 2650) (List.replicate N 1) false) ∧
    debitoDe V 2650 - soma (distribuir (debitoDe V 2650) (List.replicate N 1) false) < N ∧
    creditoApropriavel (opSplit V
      (decide (debitoDe V 2650 - soma (distribuir (debitoDe V 2650) (List.replicate N 1) false) = 0))) = 0 := by
  obtain ⟨h1, h2⟩ := t5_residuo_modelo (debitoDe V 2650) N hN hnd
  refine ⟨h1, h2, ?_⟩
  have hf : decide (debitoDe V 2650
      - soma (distribuir (debitoDe V 2650) (List.replicate N 1) false) = 0) = false := by
    simp; omega
  rw [hf]
  exact sem_extincao_sem_credito (opSplit V false) rfl rfl rfl rfl

end Split

end BrTaxChecks.TeoremasBrechas
