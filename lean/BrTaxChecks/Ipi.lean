namespace BrTaxChecks.Ipi

/-!
IPI: valor tributável entre firmas interdependentes, créditos (Decreto 7.212/2010 e Lei 9.779/1999) e alíquota
a partir de 2027 (ADCT, art. 126, III, e LC 214/2025, art. 454).

Valores em centavos, alíquotas em pontos-base (1500 = 15%); a divisão inteira trunca. Data de referência: 25/12/2026.
A tabela da TIPI não está no registro: toda alíquota é parâmetro.
-/

/-- `DEC7212:art.189`: aliquota sobre o valor tributavel (trunca o centavo). -/
def ipi (aliq valor : Nat) : Nat := aliq * valor / 10000

/-- O IPI não diminui quando o valor tributável aumenta. -/
theorem ipi_mono (a : Nat) {v w : Nat} (h : v ≤ w) : ipi a v ≤ ipi a w := by
  have := Nat.mul_le_mul_left a h
  unfold ipi
  omega

/-- Participacao em bps: `LEI4502:art.42:inc.I`, `DEC7212:art.612:inc.I` ("quinze por cento ou mais").
Vendas do ano anterior em bps: `DEC7212:art.612:inc.III` (mais de 20% com exclusividade, mais de 50% nos
demais). Outras hipoteses (gerente comum, unica adquirente, participacao): `DEC7212:art.612:inc.II`,
`DEC7212:art.612:inc.IV`, `DEC7212:art.612:inc.V`. -/
def interdependente (participacao vendas : Nat) (exclusividade outraHipotese : Bool) : Bool :=
  decide (1500 ≤ participacao) || decide ((if exclusividade then 2000 else 5000) < vendas) || outraHipotese

/-- `LEI4502:art.15:inc.I`, `DEC7212:art.195:inc.I`: piso so entre interdependentes. -/
def valorTributavel (inter : Bool) (preco piso : Nat) : Nat := if inter then max preco piso else preco

inductive Saida where
  | tributada | aliquotaZero | isenta | naoTributada
  deriving DecidableEq

/-- `LEI9779:art.11`, `DEC7212:art.254:inc.I:al.a`: credito do insumo mantido (inclusive saida isenta ou a
zero) e estornado se o produto e NT. -/
def creditoMantido (s : Saida) (credito : Nat) : Nat := if s = .naoTributada then 0 else credito

/-- `DEC7212:art.227`: compra de atacadista nao contribuinte gera credito calculado sobre 50% do valor. -/
def creditoAtacadistaNC (a valorNota : Nat) : Nat := ipi a (valorNota / 2)

/-- `LCP214:art.454`: zera a aliquota de produto com TIPI de 31/12/2023 inferior a 6,5% e industrializado na
ZFM em 2024 ou com projeto aprovado. -/
def zeradoArt454 (tipi2023 : Nat) (zfm : Bool) : Bool := zfm && decide (tipi2023 < 650)

/-- `ADCT:art.126:inc.III` para bem nao prejudicial: zero, salvo o incentivado na ZFM.
Premissa: "incentivado" = produzido na ZFM (criterio do art. 454) e nao zerado por ele. -/
def aliqIpi2027 (tipi : Nat) (zfm : Bool) : Nat := if zfm && !zeradoArt454 tipi zfm then tipi else 0

/-- A aliquota de 2027 e a antiga ou zero, e so e positiva para produto da ZFM com 6,5% ou mais. -/
theorem ipi_residual (t : Nat) (z : Bool) : aliqIpi2027 t z ≠ 0 ↔ (z = true ∧ 650 ≤ t) := by
  cases z <;> simp [aliqIpi2027, zeradoArt454] <;> omega

end BrTaxChecks.Ipi
