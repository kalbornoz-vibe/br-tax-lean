namespace BrTaxChecks.SimplesNacional

/-!
Simples Nacional e MEI (LC 123/2006, com as tabelas da LC 155/2016 até 2026 e as da LC 214/2025 em 2027 e 2028, e
os limites do MEI da LC 238/2026).

Receita em centavos (`Int`), alíquota em pontos-base, parcela a deduzir em centavos. O numerador
`R * alíquota - PD * 10000` é o DAS anual em regime estável (R = RBT12), em centavos × 10000: trabalhar com ele evita a
divisão. Data de referência: 25/12/2026.
-/

inductive Anexo | I | II | III | IV | V
  deriving DecidableEq, Repr

/-- `LC123:art.3:inc.II`: limite da empresa de pequeno porte (R$ 4.800.000,00). -/
def limiteEPP : Int := 480000000

/-- `LC123:art.13-A`: sublimite de ICMS/ISS (R$ 3.600.000,00). -/
def sublimite : Int := 360000000

/-- Seis faixas com limites comuns a todos os anexos. -/
def num6 (R a1 a2 a3 a4 a5 a6 p2 p3 p4 p5 p6 : Int) : Int :=
  if R ≤ 18000000 then R * a1
  else if R ≤ 36000000 then R * a2 - p2 * 10000
  else if R ≤ 72000000 then R * a3 - p3 * 10000
  else if R ≤ 180000000 then R * a4 - p4 * 10000
  else if R ≤ 360000000 then R * a5 - p5 * 10000
  else R * a6 - p6 * 10000

/-- Tabelas vigentes ate 2026: `LC155:anexo.I`, `LC155:anexo.II`, `LC155:anexo.III`, `LC155:anexo.IV`,
`LC155:anexo.V`. Fora do dominio (R > 4,8 milhoes) a formula da 6a faixa e extrapolada. -/
def das : Anexo → Int → Int
  | .I, R => num6 R 400 730 950 1070 1430 1900 594000 1386000 2250000 8730000 37800000
  | .II, R => num6 R 450 780 1000 1120 1470 3000 594000 1386000 2250000 8550000 72000000
  | .III, R => num6 R 600 1120 1350 1600 2100 3300 936000 1764000 3564000 12564000 64800000
  | .IV, R => num6 R 450 900 1020 1400 2200 3300 810000 1242000 3978000 18378000 82800000
  | .V, R => num6 R 1550 1800 1950 2050 2300 3050 450000 990000 1710000 6210000 54000000

/-- Tabelas de 2027 e 2028: `LCP214:anexo.I.v2`, `LCP214:anexo.II.v2`, `LCP214:anexo.III.v2`,
`LCP214:anexo.IV.v2`, `LCP214:anexo.V.v2`. -/
def das2027 : Anexo → Int → Int
  | .I, R => num6 R 400 730 950 1070 1430 1890 594000 1386000 2250000 8730000 37800000
  | .II, R => num6 R 450 780 1000 1120 1470 2990 594000 1386000 2250000 8550000 72000000
  | .III, R => num6 R 600 1120 1350 1600 2100 3290 936000 1764000 3564000 12564000 64800000
  | .IV, R => num6 R 450 900 1020 1400 2200 3290 810000 1242000 3978000 18378000 82800000
  | .V, R => num6 R 1550 1800 1950 2050 2300 3040 450000 990000 1710000 6210000 54000000

/-- 2027 e 2028: a 6a faixa fica 0,1 p.p. abaixo da atual com a mesma PD: o DAS e R/1000 menor. -/
theorem sexta_faixa_2027 (a : Anexo) (R : Int) (h : sublimite < R) : das a R - das2027 a R = R * 10 := by
  unfold sublimite at h
  cases a <;> simp only [das, das2027, num6] <;> (repeat' split) <;> omega

/-- `LC123:art.18:par.5-J` e `par.5-M`: folha sobre receita de 28% ou mais, Anexo III; abaixo, Anexo V. -/
def anexoFatorR (folha receita : Int) : Anexo := if 28 * receita ≤ 100 * folha then .III else .V

/-- `LC123:art.18-A:par.1` (81 mil), `LC238:art.2` (110 mil em 2027), `LC238:art.1:q1.art.18-A:par.1`
(140 mil a partir de 2028, `LC238:art.10:inc.I`). -/
def limiteMEI (ano : Nat) : Int := if ano ≤ 2026 then 8100000 else if ano = 2027 then 11000000 else 14000000

end BrTaxChecks.SimplesNacional
