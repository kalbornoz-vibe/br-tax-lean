namespace BrTaxChecks.Cide

/-!
CIDEs e taxas federais: CIDE-Digital (Lei 15.588/2026), CIDE-Tecnologia (Lei 10.168/2000 e MP 2.159-70/2001),
CIDE-Combustíveis (Lei 10.336/2001 e Decreto 5.060/2004), taxa de fiscalização da CVM (Lei 7.940/1989) e TCFA
(Lei 6.938/1981).

Valores em centavos, alíquotas em pontos-base (1500 = 15%); a divisão inteira trunca. Data de referência: 25/12/2026.
Datas como AAAAMMDD.
-/

/-- Parcela em pontos-base de um valor. -/
def pct (v bps : Nat) : Nat := v * bps / 10000

/-- `LEI15588:art.2:inc.VI:al.a`: receita bruta global minima, em centavos de euro (750 milhoes). -/
def limiteGlobalEur : Nat := 75000000000

/-- `LEI15588:art.2:inc.VI:al.b`: receita de servicos digitais ligada ao Brasil, em centavos de real (100 milhoes). -/
def limiteBr : Nat := 10000000000

/-- `LEI15588:art.9`: 5%. -/
def aliqDigital : Nat := 500

/-- `LEI15588:art.2:inc.VI` (cumulativamente) e `LEI15588:art.5:par.1` (soma do grupo). Os argumentos sao as
somas do grupo no ano-calendario anterior; `global` ja convertido em euros. -/
def grandePorte (globalEur br : Nat) : Bool := decide (limiteGlobalEur ≤ globalEur ∧ limiteBr ≤ br)

/-- CIDE-Digital do mes: `LEI15588:art.7` e `art.9`. O porte vem do ano anterior; a base e a receita do mes. -/
def cideDigital (globalEur brAnterior receitaMes : Nat) : Nat :=
  if grandePorte globalEur brAnterior then pct receitaMes aliqDigital else 0

/-- `LEI10168:art.2:par.4`: 10%. -/
def aliqTec : Nat := 1000

/-- `MP2159-70:art.4:par.1:inc.I`: percentual do credito sobre royalties de patentes e marcas, por ano de
encerramento do periodo de apuracao. -/
def creditoPct (ano : Nat) : Nat :=
  if ano < 2001 then 0 else if ano ≤ 2003 then 100 else if ano ≤ 2008 then 70
  else if ano ≤ 2013 then 30 else 0

theorem credito_extinto_desde_2014 (ano : Nat) (h : 2014 ≤ ano) : creditoPct ano = 0 := by
  unfold creditoPct
  repeat (split; omega)
  rfl

inductive Comb | gasolina | diesel | qav | outrosQuerosenes | oleoAlto | oleoBaixo | glp | etanol
  deriving DecidableEq, Repr

/-- `LEI10336:art.5`, por m3 ou tonelada. -/
def teto : Comb → Nat
  | .gasolina => 86000 | .diesel => 39000 | .qav => 9210 | .outrosQuerosenes => 9210
  | .oleoAlto => 4090 | .oleoBaixo => 4090 | .glp => 25000 | .etanol => 3720

/-- `DEC5060:art.1` e `art.1-A` (gasolina zero de 10/10/2026 a 31/12/2026). -/
def aliqDecreto (data : Nat) : Comb → Nat
  | .gasolina => if 20261010 ≤ data ∧ data ≤ 20261231 then 0 else 10000
  | _ => 0

/-- O decreto nunca ultrapassa o teto legal (`LEI10336:art.9`), em qualquer data. -/
theorem decreto_respeita_teto (data : Nat) (c : Comb) : aliqDecreto data c ≤ teto c := by
  cases c <;> simp [aliqDecreto, teto]
  split <;> omega

/-- `LEI7940:anexo.I:lin.22` a `lin.31`: fundos, por classe de cotas (`LEI7940:art.4:par.1`). -/
def taxaFundo (pl : Nat) : Nat :=
  if pl ≤ 503148920 then 316229 else if pl ≤ 1006297840 then 474342
  else if pl ≤ 2012595680 then 711515 else if pl ≤ 4025191360 then 948688
  else if pl ≤ 8050382720 then 1264914 else if pl ≤ 16100765440 then 2023866
  else if pl ≤ 32201530880 then 3035796 else if pl ≤ 64403061760 then 4047729
  else if pl ≤ 128806121520 then 5059662 else 5692121

/-- `LEI7940:anexo.I:lin.32` a `lin.36`: mercados organizados e infraestruturas; PL de 31/12 do ano anterior
(`LEI7940:art.4:par.4:inc.I`). -/
def taxaMercado (pl : Nat) : Nat :=
  if pl ≤ 400000000 then 112419 else if pl ≤ 2800000000 then 224838
  else if pl ≤ 25000000000 then 975399 else if pl ≤ 130000000000 then 6512373 else 60000000

/-- `LEI6938:art.17-P`: credito da taxa estadual ou municipal paga, ate 60% da TCFA. -/
def tcfaLiquida (tcfa paga : Nat) : Nat := tcfa - min paga (pct tcfa 6000)

theorem tcfa_liquida_minimo_quarenta (t p : Nat) : pct t 4000 ≤ tcfaLiquida t p ∧ tcfaLiquida t p ≤ t := by
  unfold tcfaLiquida pct; omega

end BrTaxChecks.Cide
