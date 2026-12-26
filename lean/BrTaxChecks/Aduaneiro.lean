namespace BrTaxChecks.Aduaneiro

/-!
Imposto de Importação, Imposto de Exportação e tributos sobre a importação: remessas postais (DL 1.804/1980),
bagagem (Decreto 6.759/2009), PIS/Cofins-Importação (Lei 10.865/2004), CBS e IBS na importação (LC 214/2025)
e base do Imposto de Exportação (DL 1.578/1977).

Remessas e bagagem em centavos de US$; o resto em centavos de R$. Alíquotas em pontos-base; a divisão inteira trunca.
Câmbio e ICMS não são modelados. Data de referência: 25/12/2026.
-/

/-- `DEL1804:art.1:par.2-A`: 20% até US$ 50,00; acima, 60% menos US$ 20,00 (limite de US$ 3.000,00,
`DEL1804:art.1:par.2`, não embutido na função). -/
def iiRemessa (v : Nat) : Int :=
  if v ≤ 5000 then ((v * 2000 / 10000 : Nat) : Int) else ((v * 6000 / 10000 : Nat) : Int) - 2000

/-- A tabela legal é não decrescente no valor da remessa. -/
theorem ii_remessa_monotono (v w : Nat) (h : v ≤ w) : iiRemessa v ≤ iiRemessa w := by
  unfold iiRemessa
  split <;> split <;> omega

/-- Imposto nunca negativo e nunca acima de 60% do valor. -/
theorem ii_remessa_limites (v : Nat) : 0 ≤ iiRemessa v ∧ iiRemessa v * 10000 ≤ (v : Int) * 6000 := by
  unfold iiRemessa
  split <;> omega

/-- `LEI10865:art.8:inc.I`: 2,1% + 9,65% sobre o valor aduaneiro (`LEI10865:art.7:inc.I`). -/
def pisCofinsImp (va : Nat) : Nat := va * 1175 / 10000

/-- `DEC6759:art.101` e `art.102:inc.I`: 50% sobre o excedente da isenção `l` (fixada por ato externo).
A subtração saturada em `Nat` é a própria isenção. -/
def iiBagagem (v l : Nat) : Nat := (v - l) * 5000 / 10000

/-- `LCP214:art.69`: valor aduaneiro + II + acréscimos (antidumping, AFRMM etc.); o IPI fica fora. -/
def cbsIbsImp (va ii acresc t : Nat) : Nat := (va + ii + acresc) * t / 10000

/-- `LCP214:art.29:par.2:inc.I` e `par.4`: 0,33% por dia, limitada a 20% (em bps). -/
def multaMora (dias : Nat) : Nat := min (dias * 33) 2000

/-- `DEL1578:art.2:par.3`: a base não é inferior ao custo com tributos acrescido de 15%. -/
def baseIE (preco custo : Nat) : Nat := max preco (custo * 115 / 100)

def impostoExp (preco custo a : Nat) : Nat := baseIE preco custo * a / 10000

/-- Abaixo do piso o imposto não depende do preço praticado. -/
theorem ie_abaixo_do_piso_independe_do_preco (p1 p2 c a : Nat)
    (h1 : p1 ≤ c * 115 / 100) (h2 : p2 ≤ c * 115 / 100) : impostoExp p1 c a = impostoExp p2 c a := by
  unfold impostoExp baseIE
  rw [Nat.max_eq_right h1, Nat.max_eq_right h2]

end BrTaxChecks.Aduaneiro
