namespace BrTaxChecks.Irpf

/-!
IRPF: tabelas mensal e anual, redução do imposto e tributação mínima (Lei 9.250/1995), ganho de capital (Lei
8.981/1995), atividade rural (Lei 8.023/1990) e tabela regressiva da previdência (Lei 11.053/2004). Fatos geradores
a partir de 1º/1/2026.

Valores em centavos, alíquotas em pontos-base (1500 = 15%); a divisão inteira trunca. Data de referência: 25/12/2026.
-/

/-- Tabela mensal desde maio/2025: `LEI11482:art.1:inc.XII` (redacao da `LEI15191:art.2`). -/
def irMensal (b : Nat) : Nat :=
  if b ≤ 242880 then 0 else if b ≤ 282665 then b * 75 / 1000 - 18216
  else if b ≤ 375105 then b * 150 / 1000 - 39416 else if b ≤ 466468 then b * 225 / 1000 - 67549
  else b * 275 / 1000 - 90873

/-- Desconto simplificado mensal: 25% da faixa zero, `LEI9250:art.4:par.2`. -/
def descontoMensal : Nat := 242880 * 25 / 100

/-- Reducao mensal, `LEI9250:art.3-A`, limitada ao imposto (`LEI9250:art.3-A:par.1`). -/
def reducaoMensal (rend imposto : Nat) : Nat :=
  if rend ≤ 500000 then min 31289 imposto
  else if rend ≤ 735000 then min (97862 - rend * 133145 / 1000000) imposto else 0

/-- IRRF mensal (`LEI9250:art.3-A`) com desconto simplificado (`LEI9250:art.4:par.2`). A subtracao nao
satura (reducao limitada ao imposto). -/
def irrfSimples (rend : Nat) : Nat :=
  irMensal (rend - descontoMensal) - reducaoMensal rend (irMensal (rend - descontoMensal))

/-- Nao ha salto em R$ 5.000,00 nem em R$ 7.350,00 (diferencas de ate 1 centavo). -/
theorem reducao_mensal_sem_salto :
    reducaoMensal 500000 100000 = 31289 ∧ reducaoMensal 500001 100000 = 31290 ∧
    reducaoMensal 735000 100000 = 1 ∧ reducaoMensal 735001 100000 = 0 := by decide

/-- Tabela anual: soma das 12 mensais (`LEI11482:art.1:par.unico`). -/
def irAnual (b : Nat) : Nat :=
  if b ≤ 2914560 then 0 else if b ≤ 3391980 then b * 75 / 1000 - 218592
  else if b ≤ 4501260 then b * 150 / 1000 - 472992 else if b ≤ 5597616 then b * 225 / 1000 - 810588
  else b * 275 / 1000 - 1090476

/-- Reducao anual, `LEI9250:art.11-A`, limitada ao imposto (`LEI9250:art.11-A:par.1`). -/
def reducaoAnual (rend imposto : Nat) : Nat :=
  if rend ≤ 6000000 then min 269415 imposto
  else if rend ≤ 8820000 then min (842973 - rend * 95575 / 1000000) imposto else 0

/-- Imposto anual com deducoes `ded` (`LEI9250:art.8`). -/
def impostoAnual (rend ded : Nat) : Nat := irAnual (rend - ded) - reducaoAnual rend (irAnual (rend - ded))

/-- Aliquota efetiva nunca supera a marginal maxima de 27,5%. -/
theorem irAnual_ate_marginal (b : Nat) : irAnual b ≤ b * 275 / 1000 := by
  unfold irAnual; repeat' split
  all_goals omega

/-- `LEI9250:art.16-A:par.2`: aliquota (REND/60.000 - 10)% entre R$ 600 mil e R$ 1,2 milhao; 10% dai em
diante. Em centavos: REND × (REND − 60.000.000) / 600.000.000. Premissa: aliquota sem arredondamento. -/
def minimo (r : Nat) : Nat :=
  if r ≤ 60000000 then 0 else if r < 120000000 then r * (r - 60000000) / 600000000 else r / 10

theorem rampa_continua :
    minimo 60000000 = 0 ∧ minimo 60000001 = 0 ∧ minimo 119999999 = 11999999 ∧ minimo 120000000 = 12000000 := by
  decide

/-- `LEI8981:art.21`, incisos I a IV (aliquotas por mil). -/
def gc (g : Nat) : Nat :=
  (min g 500000000 * 150 + (min g 1000000000 - 500000000) * 175
    + (min g 3000000000 - 1000000000) * 200 + (g - 3000000000) * 225) / 1000

/-- `LEI11053:art.1`: aliquota pelo prazo de acumulacao, em meses. -/
def aliqPrev (m : Nat) : Nat :=
  if m ≤ 24 then 35 else if m ≤ 48 then 30 else if m ≤ 72 then 25 else if m ≤ 96 then 20
  else if m ≤ 120 then 15 else 10

/-- `LEI8023:art.5`: a opcao limita a base a 20% da receita bruta. -/
def baseRural (receita resultado : Nat) : Nat := min resultado (receita * 20 / 100)

/-- O IR anual sobre a atividade rural isolada nunca passa de 5,5% da receita bruta, qualquer que seja a margem. -/
theorem rural_ate_5_5_da_receita (receita resultado : Nat) :
    irAnual (baseRural receita resultado) ≤ receita * 55 / 1000 := by
  have := irAnual_ate_marginal (baseRural receita resultado)
  unfold baseRural at *; omega

end BrTaxChecks.Irpf
