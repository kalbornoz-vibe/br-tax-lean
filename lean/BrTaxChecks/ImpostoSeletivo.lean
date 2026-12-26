namespace BrTaxChecks.ImpostoSeletivo

/-!
Imposto Seletivo: LC 214/2025, arts. 409 a 438, e alíquotas da MP 1.399/2026 (veículos, bebidas alcoólicas e bens
minerais).

Alíquotas em pontos-base (1500 = 15%); fatores de conversão em centésimos (121 = 1,21); a divisão inteira trunca.
Data de referência: 25/12/2026.
-/

/-- Teor em centésimos de % (1400 = 14%). 22.06: 8% até 14%; 16% acima (`MP1399:anexo.IV:lin.5` e `lin.8`). -/
def aliq2206 (teor : Nat) : Nat := if teor ≤ 1400 then 800 else 1600

/-- 2208.90.00 "refrescante" abaixo de 8%: 16% (`MP1399:anexo.IV:lin.9`); 8% ou mais: "demais" da
22.08, 24% (`lin.11`). -/
def aliq2208 (teor : Nat) : Nat := if teor < 800 then 1600 else 2400

/-- `MP1399:anexo.VI`: redução (em %) pelo volume de álcool (litros) do ano anterior, das partes relacionadas
somadas (`MP1399:art.6:par.1:inc.II:al.b`). -/
def reducaoPequeno (litros : Nat) : Nat :=
  if litros ≤ 50000 then 40 else if litros ≤ 125000 then 20 else if litros ≤ 250000 then 10 else 0

/-- Ajustes em bps da posição 87.03 (`MP1399:anexo.II`); `pot` é a faixa de potência. -/
structure Ajustes where
  fonte : Int
  eficiencia : Int
  pot : Int
  estrutura : Int
  reciclagem : Int

/-- Os valores de cada ajuste ficam dentro das faixas do Anexo II. -/
def Ajustes.valido (j : Ajustes) : Prop :=
  -200 ≤ j.fonte ∧ j.fonte ≤ 1200 ∧ -200 ≤ j.eficiencia ∧ j.eficiencia ≤ 0 ∧
  -215 ≤ j.pot ∧ j.pot ≤ 650 ∧ -100 ≤ j.estrutura ∧ j.estrutura ≤ 0 ∧
  -200 ≤ j.reciclagem ∧ j.reciclagem ≤ 0

/-- Alíquota inicial (`MP1399:anexo.I`: 6,3%) mais ajustes, antes do piso. -/
def inicialVeiculo (j : Ajustes) : Int := 630 + j.fonte + j.eficiencia + j.pot + j.estrutura + j.reciclagem

/-- Alíquota final em centésimos de bps, antes do piso: fator 1,21 (`MP1399:anexo.V`). -/
def finalVeiculo (j : Ajustes) : Int := inicialVeiculo j * 121

/-- Intervalo da soma antes do piso (auxiliar). -/
theorem faixa_veiculo (j : Ajustes) (h : j.valido) : -34485 ≤ finalVeiculo j ∧ finalVeiculo j ≤ 300080 := by
  unfold Ajustes.valido at h
  unfold finalVeiculo inicialVeiculo
  omega

/-- Piso de 0% (`DEC12549:art.3:par.unico`), aplicável ao Seletivo por remissão (`MP1399:art.3:par.2:inc.I`). -/
def finalComPiso (j : Ajustes) : Int := max 0 (finalVeiculo j)

/-- Com o piso, a alíquota final fica entre 0% e 30,008%. -/
theorem faixa_veiculo_com_piso (j : Ajustes) (h : j.valido) : 0 ≤ finalComPiso j ∧ finalComPiso j ≤ 300080 := by
  have := faixa_veiculo j h
  unfold finalComPiso
  omega

/-- Ajuste de potência da 87.03 em bps, por kW (`MP1399:anexo.II:lin.21` a `lin.31`). -/
def ajustePotencia (kw : Nat) : Int :=
  if kw ≤ 55 then -215 else if kw ≤ 66 then -175 else if kw ≤ 72 then -25 else if kw ≤ 85 then 0
  else if kw ≤ 105 then 75 else if kw ≤ 132 then 150 else if kw ≤ 165 then 300 else if kw ≤ 200 then 350
  else if kw ≤ 240 then 400 else if kw ≤ 290 then 625 else 650

/-- Bens minerais: respeitado o teto de 0,25% (`LCP214:art.422:par.2`), o IS é no máximo 1/400 do valor de mercado. -/
theorem teto_mineral (v a : Nat) (h : a ≤ 25) : a * v / 10000 ≤ v / 400 := by
  have hm : a * v ≤ 25 * v := Nat.mul_le_mul_right v h
  omega

end BrTaxChecks.ImpostoSeletivo
