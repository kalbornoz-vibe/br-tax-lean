namespace BrTaxChecks.Csll

/-!
CSLL: alíquotas por setor (Lei 7.689/1988, com a LC 224/2025 e a Lei 15.588/2026), compensação da base negativa
e Adicional da CSLL de 15% (Lei 15.079/2024). Fatos geradores de 2026 em diante.

Valores em centavos, alíquotas em pontos-base (1500 = 15%); a divisão inteira trunca. Data de referência: 25/12/2026.
O enquadramento de cada entidade nas categorias da LC 105 é dado.
-/

inductive Setor
  | seguradora      -- `LEI7689:art.3:inc.I`
  | resseguradora   -- `LEI7689:art.3:inc.V` (a partir de 2027)
  | financeira      -- `LEI7689:art.3:inc.I` (LC 105, art. 1, par. 1, II, III, V, VI, VII, IX, X)
  | banco           -- `LEI7689:art.3:inc.II-A`; 25% por `LEI15588:art.16:q5.art.3:inc.II-A`
  | pagamento       -- `LEI7689:art.3:inc.II-B` (IPs e LC 105, VIII, XI, XII, XIII)
  | credito         -- `LEI7689:art.3:inc.II-C` (LC 105, IV, e capitalizacao)
  | demais          -- `LEI7689:art.3:inc.III`
  deriving DecidableEq, Repr

/-- Trimestre `t` de 1 a 4. `LC224:art.14:inc.I:al.b`: o art. 7 vale a partir de 1/4/2026.
Antes disso: instituicoes de pagamento nos 9% das demais; inciso IV e capitalizacao nos 15% (premissa
sobre a redacao anterior). Bancos: 25% a partir de 1/4/2027 (`LEI15588:art.40:inc.I`: primeiro dia do quarto
mes subsequente ao da publicacao, 16/12/2026). -/
def aliq (s : Setor) (ano t : Nat) : Nat :=
  let antes := ano < 2026 ∨ (ano = 2026 ∧ t ≤ 1)
  match s with
  | .seguradora => 1500
  | .resseguradora => if ano ≤ 2026 then 1500 else 900
  | .financeira => 1500
  | .banco => if ano < 2027 ∨ (ano = 2027 ∧ t ≤ 1) then 2000 else 2500
  | .pagamento => if antes then 900 else if ano ≤ 2027 then 1200 else 1500
  | .credito => if antes then 1500 else if ano ≤ 2027 then 1750 else 2000
  | .demais => 900

def csll (a base : Nat) : Nat := base * a / 10000

/-- No 1º trimestre de 2027: demais < pagamento < financeira < crédito < banco. -/
theorem ordem_2027 :
    aliq .demais 2027 1 < aliq .pagamento 2027 1 ∧ aliq .pagamento 2027 1 < aliq .financeira 2027 1 ∧
    aliq .financeira 2027 1 < aliq .credito 2027 1 ∧ aliq .credito 2027 1 < aliq .banco 2027 1 := by decide

/-- A partir de 2028, pagamento iguala a financeira comum; o inciso IV chega a 20% e o banco, a 25%. -/
theorem convergencia_2028 (ano t : Nat) (h : 2028 ≤ ano) :
    aliq .credito ano t + 500 = aliq .banco ano t ∧ aliq .pagamento ano t = aliq .financeira ano t := by
  have h1 : ¬ ano < 2026 := by omega
  have h2 : ¬ ano = 2026 := by omega
  have h3 : ¬ ano ≤ 2027 := by omega
  have h4 : ¬ ano < 2027 := by omega
  have h5 : ¬ ano = 2027 := by omega
  simp [aliq, h1, h2, h3, h4, h5]

/-- `LEI9065:art.16` e `LEI8981:art.58`: base negativa compensada até 30% do lucro ajustado. -/
def compensavel (lucro neg : Nat) : Nat := min neg (lucro * 30 / 100)

def baseTrava (lucro neg : Nat) : Nat := lucro - compensavel lucro neg

/-- Por maior que seja o estoque negativo, ao menos 70% do lucro ajustado e tributado. -/
theorem trava_piso_70 (lucro neg : Nat) : lucro * 70 / 100 ≤ baseTrava lucro neg := by
  unfold baseTrava compensavel; omega

def limiteGrupo : Nat := 75000000000  -- EUR 750 milhoes, em centimos

def atinge (r : Nat) : Nat := if limiteGrupo ≤ r then 1 else 0

/-- `LEI15079:art.4`: 2 dos 4 anos fiscais anteriores. -/
def noEscopo (a b c d : Nat) : Bool := 2 ≤ atinge a + atinge b + atinge c + atinge d

/-- Aliquota efetiva em centesimos de milesimo de ponto percentual (15% = 150000), arredondada na
quarta casa decimal do percentual (`LEI15079:art.17:par.1:inc.III`). -/
def aliqEfetiva (tributos lucro : Nat) : Nat := (tributos * 1000000 * 2 + lucro) / (2 * lucro)

/-- `LEI15079:anexo.VI` e `LEI15079:anexo.VII`: percentuais da folha e dos ativos, em decimos de por cento. -/
def pctFolha (ano : Nat) : Nat :=
  if ano = 2025 then 96 else if ano = 2026 then 94 else if ano = 2027 then 92 else if ano = 2028 then 90
  else if ano = 2029 then 82 else if ano = 2030 then 74 else if ano = 2031 then 66
  else if ano = 2032 then 58 else 50

def pctAtivo (ano : Nat) : Nat :=
  if ano = 2025 then 76 else if ano = 2026 then 74 else if ano = 2027 then 72 else if ano = 2028 then 70
  else if ano = 2029 then 66 else if ano = 2030 then 62 else if ano = 2031 then 58
  else if ano = 2032 then 54 else 50

def exclusao (ano folha ativo : Nat) : Nat := (folha * pctFolha ano + ativo * pctAtivo ano) / 1000

/-- `LEI15079:art.28` sem ajuste do art. 29. `lucro - excl` satura: lucro excedente e so o positivo (art. 21).
`150000 - aliqEfetiva` satura: percentual e so a diferenca positiva (art. 20). -/
def adicional (escopo : Bool) (tributos lucro excl : Nat) : Nat :=
  if escopo then (150000 - aliqEfetiva tributos lucro) * (lucro - excl) / 1000000 else 0

/-- Receita muito alta em um unico ano dos quatro nao basta. -/
theorem um_ano_nao_basta (a : Nat) : noEscopo a 0 0 0 = false := by
  unfold noEscopo atinge limiteGrupo; simp; split <;> omega

theorem sem_excedente_sem_adicional (e : Bool) (t l x : Nat) (h : l ≤ x) : adicional e t l x = 0 := by
  unfold adicional
  rw [Nat.sub_eq_zero_of_le h]; simp

/-- A exclusao por substancia so encolhe: cada ano de 2025 a 2033 exclui no maximo o que o anterior excluia. -/
theorem exclusao_decrescente (ano folha ativo : Nat) (h : 2025 ≤ ano ∧ ano ≤ 2032) :
    exclusao (ano + 1) folha ativo ≤ exclusao ano folha ativo := by
  have : ano = 2025 ∨ ano = 2026 ∨ ano = 2027 ∨ ano = 2028 ∨ ano = 2029 ∨ ano = 2030 ∨ ano = 2031 ∨
      ano = 2032 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [exclusao, pctFolha, pctAtivo] <;> omega

/-- Efetiva de 10% sem exclusao: o Adicional completa exatamente ate 15% (instancia). -/
theorem completa_ate_15 : adicional true 10000000000 100000000000 0 + 10000000000 =
    100000000000 * 15 / 100 := by decide

end BrTaxChecks.Csll
