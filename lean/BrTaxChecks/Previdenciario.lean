namespace BrTaxChecks.Previdenciario

/-!
Contribuições previdenciárias: segurado e servidor (EC 103/2019), contribuinte individual e RAT (Lei 8.212/1991 e
RPS), cronograma da CPRB (Lei 12.546/2011) e patronal dos Municípios (Lei 8.212/1991, art. 22, § 17).

Valores em centavos, alíquotas em pontos-base (2000 = 20%). Para não truncar, as contribuições são devolvidas em
centavo × ponto-base. Salário mínimo (`sm`) e teto do RGPS (`teto`) são parâmetros. Data de referência: 25/12/2026.
-/

/-- Parcela de `x` entre `lo` e `hi` (a subtração em `Nat` satura: abaixo da faixa a parcela é zero).
`EC103:art.28:par.1` -/
def faixa (x lo hi : Nat) : Nat := min x hi - lo

/-- Ordem das faixas: `sm` ≤ R$ 2.000 ≤ R$ 3.000 ≤ teto. Reajustes dos valores são premissa externa. -/
structure Faixas where
  sm : Nat
  f2 : Nat
  f3 : Nat
  teto : Nat
  h1 : sm ≤ f2
  h2 : f2 ≤ f3
  h3 : f3 ≤ teto

/-- `EC103:art.28:inc.I` a `inc.IV`, aplicadas por faixa (`EC103:art.28:par.1`). -/
def segurado (t : Faixas) (x : Nat) : Nat :=
  750 * faixa x 0 t.sm + 900 * faixa x t.sm t.f2 + 1200 * faixa x t.f2 t.f3 + 1400 * faixa x t.f3 t.teto

/-- `min`, isolado para que a aritmética linear o trate como termo opaco. -/
def ate (v b : Nat) : Nat := min v b

/-- Uma faixa com alíquota até `M` é monótona e o acréscimo cabe no intervalo que o salário percorreu nela. -/
theorem banda (M k x y lo hi : Nat) (hk : k ≤ M) (h : x ≤ y) (hl : lo ≤ hi) :
    k * faixa x lo hi ≤ k * faixa y lo hi ∧
    k * faixa y lo hi + M * ate x hi + M * ate y lo ≤ k * faixa x lo hi + M * ate y hi + M * ate x lo := by
  have m : faixa x lo hi ≤ faixa y lo hi := by unfold faixa; omega
  have d : faixa y lo hi + ate x hi + ate y lo ≤ faixa x lo hi + ate y hi + ate x lo := by
    unfold faixa ate; omega
  refine ⟨Nat.mul_le_mul_left k m, ?_⟩
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le m
  have d' := Nat.mul_le_mul_left M d
  rw [ht] at d' ⊢
  simp only [Nat.mul_add] at d' ⊢
  have : k * t ≤ M * t := Nat.mul_le_mul_right t hk
  omega

/-- `g` é monótona e o acréscimo de `x` a `y` cabe em `M` vezes o intervalo percorrido entre `lo` e `hi`. -/
def Passo (M : Nat) (g : Nat → Nat) (x y lo hi : Nat) : Prop :=
  g x ≤ g y ∧ g y + M * ate x hi + M * ate y lo ≤ g x + M * ate y hi + M * ate x lo

/-- Faixas contíguas se somam. -/
theorem junta (M : Nat) (g k : Nat → Nat) (x y a b c : Nat) (h1 : Passo M g x y a b) (h2 : Passo M k x y b c) :
    Passo M (fun v => g v + k v) x y a c := by
  simp only [Passo] at *; omega

/-- A contribuição do segurado não tem salto: cresce com o salário e nunca mais que 14% do acréscimo. -/
theorem segurado_sem_salto (t : Faixas) (x y : Nat) (h : x ≤ y) :
    segurado t x ≤ segurado t y ∧ segurado t y ≤ segurado t x + 1400 * (y - x) := by
  have a : Passo 1400 (fun v => 750 * faixa v 0 t.sm) x y 0 t.sm :=
    banda 1400 750 x y 0 t.sm (by omega) h (Nat.zero_le _)
  have b : Passo 1400 (fun v => 900 * faixa v t.sm t.f2) x y t.sm t.f2 :=
    banda 1400 900 x y t.sm t.f2 (by omega) h t.h1
  have c : Passo 1400 (fun v => 1200 * faixa v t.f2 t.f3) x y t.f2 t.f3 :=
    banda 1400 1200 x y t.f2 t.f3 (by omega) h t.h2
  have d : Passo 1400 (fun v => 1400 * faixa v t.f3 t.teto) x y t.f3 t.teto :=
    banda 1400 1400 x y t.f3 t.teto (by omega) h t.h3
  have s : Passo 1400 (segurado t) x y 0 t.teto := junta _ _ _ _ _ _ _ _ (junta _ _ _ _ _ _ _ _ (junta _ _ _ _ _ _ _ _ a b) c) d
  unfold Passo at s
  have z : ate y 0 = ate x 0 := by simp [ate]
  have m : ate y t.teto + x ≤ ate x t.teto + y := by unfold ate; omega
  omega

/-- Servidor federal: alíquota de 14% com reduções e acréscimos por faixa. `EC103:art.11:par.1`,
`EC103:art.11:par.2`. Valores nominais do texto; `sm` parametrizado (`sm ≤ 200000`). -/
def servidor (sm x : Nat) : Nat :=
  750 * faixa x 0 sm + 900 * faixa x sm 200000 + 1200 * faixa x 200000 300000 +
  1400 * faixa x 300000 583945 + 1450 * faixa x 583945 1000000 + 1650 * faixa x 1000000 2000000 +
  1900 * faixa x 2000000 3900000 + 2200 * (x - 3900000)

/-- Sem salto e marginal máxima de 22%. -/
theorem servidor_sem_salto (sm x y : Nat) (hs : sm ≤ 200000) (h : x ≤ y) :
    servidor sm x ≤ servidor sm y ∧ servidor sm y ≤ servidor sm x + 2200 * (y - x) := by
  have a : Passo 2200 (fun v => 750 * faixa v 0 sm) x y 0 sm :=
    banda 2200 750 x y 0 sm (by omega) h (Nat.zero_le _)
  have b : Passo 2200 (fun v => 900 * faixa v sm 200000) x y sm 200000 :=
    banda 2200 900 x y sm 200000 (by omega) h hs
  have c : Passo 2200 (fun v => 1200 * faixa v 200000 300000) x y 200000 300000 :=
    banda 2200 1200 x y 200000 300000 (by omega) h (by omega)
  have d : Passo 2200 (fun v => 1400 * faixa v 300000 583945) x y 300000 583945 :=
    banda 2200 1400 x y 300000 583945 (by omega) h (by omega)
  have e : Passo 2200 (fun v => 1450 * faixa v 583945 1000000) x y 583945 1000000 :=
    banda 2200 1450 x y 583945 1000000 (by omega) h (by omega)
  have f : Passo 2200 (fun v => 1650 * faixa v 1000000 2000000) x y 1000000 2000000 :=
    banda 2200 1650 x y 1000000 2000000 (by omega) h (by omega)
  have g : Passo 2200 (fun v => 1900 * faixa v 2000000 3900000) x y 2000000 3900000 :=
    banda 2200 1900 x y 2000000 3900000 (by omega) h (by omega)
  have s := junta _ _ _ _ _ _ _ _ (junta _ _ _ _ _ _ _ _ (junta _ _ _ _ _ _ _ _ (junta _ _ _ _ _ _ _ _
    (junta _ _ _ _ _ _ _ _ (junta _ _ _ _ _ _ _ _ a b) c) d) e) f) g
  simp only [Passo] at s
  have z : ate y 0 = ate x 0 := by simp [ate]
  have tx : x - 3900000 + ate x 3900000 = x := by unfold ate; omega
  have ty : y - 3900000 + ate y 3900000 = y := by unfold ate; omega
  have tm : ate x 3900000 ≤ ate y 3900000 := by unfold ate; omega
  have tn : x - 3900000 ≤ y - 3900000 := by omega
  unfold servidor
  omega

/-- `LEI8212:art.21` (redação da Lei 9.876: 20% sobre o salário de contribuição) menos a dedução de 45% da
patronal efetivamente recolhida, limitada a 9% do salário de contribuição (`LEI8212:art.30:par.4`).
`patronal` em centavo × bps. -/
def ciLiquido (teto rem patronal : Nat) : Nat :=
  2000 * min rem teto - min (patronal * 45 / 100) (900 * min rem teto)

/-- Com patronal de 20% sobre toda a remuneração (`LEI8212:art.22:inc.III`), o individual paga 11% até o
teto. Sem patronal (entidade imune, `RPS:art.216:par.26`), paga 20%. -/
theorem ci_11_ou_20 (teto rem : Nat) :
    ciLiquido teto rem (2000 * rem) = 1100 * min rem teto ∧ ciLiquido teto rem 0 = 2000 * min rem teto := by
  unfold ciLiquido; omega

/-- FAP em décimos de milésimo (5000 a 20000), `RPS:art.202-A:par.1`; alíquota final em bps × 10000. -/
def ratFap (rat fap : Nat) : Nat := rat * fap

/-- A alíquota efetiva fica entre 0,5% e 6%. -/
theorem rat_fap_faixa (rat fap : Nat) (hr : rat = 100 ∨ rat = 200 ∨ rat = 300) (h1 : 5000 ≤ fap)
    (h2 : fap ≤ 20000) : 50 * 10000 ≤ ratFap rat fap ∧ ratFap rat fap ≤ 600 * 10000 := by
  unfold ratFap; rcases hr with rfl | rfl | rfl <;> omega

/-- % das alíquotas de receita bruta. `LEI12546:art.7`, `LEI12546:art.9-A`. -/
def qCprb (ano : Nat) : Nat :=
  if ano ≤ 2024 then 100 else if ano = 2025 then 80 else if ano = 2026 then 60 else if ano = 2027 then 40 else 0

/-- % dos 20% sobre a folha. `LEI12546:art.9-A`, `LEI12546:art.9-B`. -/
def pFolha (ano : Nat) : Nat :=
  if ano ≤ 2024 then 0 else if ano = 2025 then 25 else if ano = 2026 then 50 else if ano = 2027 then 75 else 100

/-- O maior entre 5% da remuneração e 1,5 salário mínimo (`LEI8212:art.28:par.9:al.t:item.2`). -/
def limiteEducacao (sm rem : Nat) : Nat := max (rem * 5 / 100) (sm * 3 / 2)

/-- `LEI8212:art.22:par.17` (redação da Lei 14.973). `coef` em décimos (40 = 4,0). -/
def municipio (ano coef : Nat) : Nat :=
  if 40 ≤ coef then 2000
  else if ano ≤ 2024 then 800 else if ano = 2025 then 1200 else if ano = 2026 then 1600 else 2000

end BrTaxChecks.Previdenciario
