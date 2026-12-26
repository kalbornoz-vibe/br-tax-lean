namespace BrTaxChecks.Iof

/-!
IOF sobre crédito de principal definido, seguro de vida com cobertura por sobrevivência (VGBL) e títulos, no
Decreto 6.306/2007 (redação do registro em 25/12/2026).

Valores em centavos. Alíquotas em partes por 10.000.000 (0,0082% = 820; 0,38% = 38000), porque pontos-base não
representam a alíquota diária. A divisão inteira trunca uma vez por operação.
-/

def E : Nat := 10000000

def ali (v a : Nat) : Nat := v * a / E

/-- `DEC6306:art.7:inc.I:al.b:item.1` e `item.2`: 0,0082% ao dia, PJ e PF. -/
def diaria : Nat := 820

/-- `DEC6306:art.7:par.15`: adicional de 0,38%. -/
def adicional : Nat := 38000

/-- `DEC6306:art.7:inc.VI`: Simples Nacional, operação de até R$ 30.000,00. -/
def diariaSimples : Nat := 274

def limiteSimples : Nat := 3000000

/-- Principal definido: `DEC6306:art.7:inc.I:al.b` com o teto de `DEC6306:art.7:par.1`. -/
def iofDefinido (d v dias : Nat) : Nat := v * (d * min dias 365 + adicional) / E

def iofSimples (v dias : Nat) : Nat :=
  if v ≤ limiteSimples then iofDefinido diariaSimples v dias else iofDefinido diaria v dias

def limVgbl2026 : Nat := 60000000

/-- `DEC6306:art.22:par.1:inc.V`: 5% sobre o que excede R$ 600 mil no ano, somadas todas as seguradoras.
`Nat`: a subtração satura em zero abaixo do limite, como a alínea "e" do inciso I (alíquota zero). -/
def iofVgbl2026 (total : Nat) : Nat := ali (total - limVgbl2026) 500000

/-- Um centavo a mais de aporte custa no máximo um centavo a mais de IOF. -/
theorem vgbl_sem_degrau (v : Nat) :
    iofVgbl2026 v ≤ iofVgbl2026 (v + 1) ∧ iofVgbl2026 (v + 1) ≤ iofVgbl2026 v + 1 := by
  unfold iofVgbl2026 ali limVgbl2026 E; omega

/-- `DEC6306:anexo.unico:lin.2` a `lin.31`: percentual-limite do rendimento, do dia 1 ao 30. -/
def tabela : List Nat :=
  [96, 93, 90, 86, 83, 80, 76, 73, 70, 66, 63, 60, 56, 53, 50,
   46, 43, 40, 36, 33, 30, 26, 23, 20, 16, 13, 10, 6, 3, 0]

def pct (dia : Nat) : Nat := tabela.getD (dia - 1) 0

/-- A tabela é exatamente (30 − dia)/30 truncado em pontos percentuais, do dia 1 ao 30. -/
theorem tabela_e_pro_rata :
    ∀ i ∈ List.range 30, pct (i + 1) = (29 - i) * 100 / 30 := by decide

/-- `DEC6306:art.32`: 1% ao dia sobre o resgate, limitado à fração do rendimento (leitura: 1% × dias). -/
def iofTitulo (resgate rend dia : Nat) : Nat := min (resgate * dia / 100) (rend * pct dia / 100)

theorem pct_nao_passa_100 (dia : Nat) : pct dia ≤ 100 := by
  by_cases h : dia - 1 < 30
  · have : ∀ i ∈ List.range 30, tabela.getD i 0 ≤ 100 := by decide
    exact this _ (List.mem_range.mpr h)
  · unfold pct
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [tabela]; omega)]
    decide

/-- O IOF sobre títulos nunca excede o rendimento. -/
theorem titulo_menor_que_rendimento (resgate rend dia : Nat) : iofTitulo resgate rend dia ≤ rend := by
  unfold iofTitulo
  refine Nat.le_trans (Nat.min_le_right _ _) (Nat.div_le_of_le_mul ?_)
  rw [Nat.mul_comm 100]
  exact Nat.mul_le_mul_left _ (pct_nao_passa_100 dia)

/-- Resgatar mais tarde nunca aumenta o limite do IOF: a tabela não sobe. -/
theorem limite_nao_cresce_com_prazo (rend d d' : Nat) (h1 : 1 ≤ d) (h : d ≤ d') (h30 : d' ≤ 30) :
    rend * pct d' / 100 ≤ rend * pct d / 100 := by
  have mono : ∀ j ∈ List.range 30, ∀ i ∈ List.range (j + 1), tabela.getD j 0 ≤ tabela.getD i 0 := by
    decide
  have m : pct d' ≤ pct d :=
    mono (d' - 1) (List.mem_range.mpr (by omega)) (d - 1) (List.mem_range.mpr (by omega))
  have := Nat.mul_le_mul_left rend m
  omega

/-- Instância: limite de 3% do rendimento no 29º dia e zero no 30º. -/
theorem titulo_dia_29_30 :
    iofTitulo 100000000 1000000 29 = 30000 ∧ iofTitulo 100000000 1000000 30 = 0 := by decide

/-- Alíquotas do decreto frente aos máximos: 1,5% ao dia para crédito e títulos (`LEI8894:art.1`), 25% para
câmbio (`LEI8894:art.5`), seguro (`LEI9718:art.15`) e derivativos (`LEI8894:art.1:par.1`). O ouro (1%,
`LEI7766:art.4:par.unico`) coincide com o mínimo de `CF88:art.153:par.5` e não entra no teorema. -/
theorem aliquotas_dentro_dos_tetos :
    (∀ a ∈ [diaria, diariaSimples, diaria + adicional], a ≤ 150000) ∧
    (∀ a ∈ [110000, 350000, 38000], a ≤ 2500000) ∧
    (∀ a ∈ [3800, 238000, 738000, 500000], a ≤ 2500000) := by decide

end BrTaxChecks.Iof
