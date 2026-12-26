namespace BrTaxChecks.PisCofins

/-!
PIS/Cofins no regime geral até 31/12/2026: cargas cumulativa e não cumulativa, tributação concentrada de
medicamentos e PIS/Cofins-Importação. A virada para 2027 está em `TransicaoPisCofins`.

Alíquotas em pontos-base (9,25% = 925). As funções em escala devolvem o produto por 10000, sem divisão. Data de
referência: 25/12/2026.
-/

/-- Carga não cumulativa em escala 1/10000: 9,25% sobre a receita `V` menos 9,25% sobre a base de
créditos `C` (`LEI10833:art.2`, `LEI10637:art.2`, `LEI10833:art.3:par.1`), mais 4,65% sobre receitas
financeiras `F` (`DEC8426:art.1`). -/
def ncEscala (V C F : Nat) : Int := 925 * (V : Int) - 925 * C + 465 * F

/-- Carga cumulativa em escala 1/10000: 0,65% + 3% sobre o faturamento (`LEI9715:art.8:inc.I`,
`LEI9718:art.8`); receita financeira fora do faturamento (`LEI9718:art.3`). -/
def cumEscala (V : Nat) : Int := 365 * (V : Int)

/-- Obrigatoriedade do lucro real pela receita total do ano anterior acima de R$ 78 milhões
(`LEI9718:art.14:inc.I`), que leva ao não cumulativo; abaixo, supõe-se opção pelo lucro presumido,
cumulativo (`LEI10833:art.10:inc.II`, `LEI10637:art.8:inc.II`). Devolve a alíquota em bps. -/
def aliqPorReceita (receitaAnterior : Nat) : Nat := if 7800000000 < receitaAnterior then 925 else 365

/-- Medicamentos: 2,1% + 9,9% no industrial ou importador (`LEI10147:art.1:inc.I:al.a`); revendedor a
zero (`LEI10147:art.2`). Escala 1/10000. -/
def monoIndustrial (preco : Nat) : Nat := 1200 * preco

/-- Adicional de COFINS-Importação em 2026 (`LEI10865:art.8:par.21-A:inc.II`: 0,6%) não gera crédito
(`art.15:par.1-A`): pagamento e crédito diferem sempre em 60 bps. -/
def pagoImportListado (I : Nat) : Nat := (1175 + 60) * I

def creditoImportListado (I : Nat) : Nat := 1175 * I

theorem adicional_sem_credito (I : Nat) : pagoImportListado I = creditoImportListado I + 60 * I := by
  unfold pagoImportListado creditoImportListado; omega

end BrTaxChecks.PisCofins
