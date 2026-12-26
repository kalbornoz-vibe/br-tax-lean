namespace BrTaxChecks.Irpj

/-!
IRPJ: alíquota e adicional (Lei 9.249/1995), compensação de prejuízos (Lei 9.065/1995), lucro presumido com o
acréscimo da LC 224/2025 e ágio por rentabilidade futura (Lei 12.973/2014).

Valores em centavos, alíquotas em pontos-base (1500 = 15%); a divisão inteira trunca. Data de referência: 25/12/2026.
As funções com sufixo `X` devolvem o valor multiplicado por uma constante, indicada no comentário, sem truncar.
-/

def aliqBps : Nat := 1500

def adicionalBps : Nat := 1000

def limiteMensal : Nat := 2000000

/-- IRPJ × 10.000: `LEI9249:art.3` (15%) e `LEI9249:art.3:par.1` (10% sobre o que exceder R$ 20.000,00
por mês do período). A subtração em `Nat` satura: só o excedente sofre o adicional. -/
def irpjX (base meses : Nat) : Nat := base * aliqBps + (base - limiteMensal * meses) * adicionalBps

/-- O IRPJ é estritamente crescente na base. -/
theorem irpj_estritamente_crescente (a b m : Nat) : irpjX a m ≤ irpjX b m ↔ a ≤ b := by
  unfold irpjX aliqBps adicionalBps; omega

/-- `LEI9065:art.15`: compensação limitada a 30% do lucro líquido ajustado. -/
def compensacao (saldo lucro : Nat) : Nat := min saldo (lucro * 30 / 100)

/-- Saldo de prejuízo após `n` períodos com o mesmo lucro. -/
def saldoApos (saldo lucro : Nat) : Nat → Nat
  | 0 => saldo
  | n + 1 => saldoApos saldo lucro n - compensacao (saldoApos saldo lucro n) lucro

/-- Em `n` períodos não se consome mais que `n` vezes 30% do lucro. -/
theorem consumo_do_prejuizo_limitado (saldo lucro n : Nat) :
    saldo ≤ saldoApos saldo lucro n + n * (lucro * 30 / 100) := by
  induction n with
  | zero => simp [saldoApos]
  | succ n ih =>
    rw [Nat.succ_mul]
    simp only [saldoApos, compensacao]
    omega

/-- `LC224:art.4:par.5`: parcela anual da receita bruta sem acréscimo (R$ 5 milhões). -/
def limiteLc : Nat := 500000000

/-- Base presumida anual × 1.000.000. `p` = percentual em bps (`LEI9249:art.15`); `k` = acréscimo em %
(`LC224:art.4:par.4:inc.VII`: 10 em 2026; 20 a partir de 1º/1/2027, `LC239:art.15:inc.II`), aplicado só
ao que exceder o limite (`LC224:art.4:par.5`). -/
def basePresX (k p r : Nat) : Nat := r * p * 100 + (r - limiteLc) * p * k

/-- `LEI9718:art.13` e `LEI9718:art.14:inc.I`: teto de receita total do ano anterior. -/
def podePresumido (receitaAnterior : Nat) : Bool := receitaAnterior ≤ 7800000000

/-- `LEI12973:art.22`: exclusão de no máximo 1/60 do ágio por mês. -/
def exclusaoAgio (agio meses : Nat) : Nat := min agio (agio / 60 * meses)

/-- Antes de 60 meses não se exclui todo o ágio; em 60 meses o resíduo do truncamento é `agio % 60`. -/
theorem agio_prazo_e_residuo (agio m : Nat) (h : 0 < agio) (hm : m < 60) :
    exclusaoAgio agio m < agio ∧ exclusaoAgio agio 60 + agio % 60 = agio := by
  have h1 : agio / 60 * m ≤ agio / 60 * 59 := Nat.mul_le_mul_left _ (by omega)
  unfold exclusaoAgio; omega

end BrTaxChecks.Irpj
