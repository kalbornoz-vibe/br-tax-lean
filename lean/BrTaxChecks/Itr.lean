namespace BrTaxChecks.Itr

/-!
ITR (Lei 9.393/1996): tabela de alíquotas, grau de utilização, valor da terra nua tributável e imposto mínimo.

Áreas em centésimos de hectare (100 = 1 ha), valores em centavos, alíquotas em pontos-base (0,03% = 3; 20% = 2000);
a divisão inteira trunca. O grau de utilização é comparado por multiplicação cruzada, sem truncar o percentual. Data de
referência: 25/12/2026.
-/

/-- `LEI9393:art.11`, `LEI9393:art.24:lin.3` a `lin.8`: linhas = faixas de area total; colunas = GU
(0: maior que 80%; 1: 65 a 80; 2: 50 a 65; 3: 30 a 50; 4: ate 30). -/
def tabela (i : Fin 6) (c : Fin 5) : Nat :=
  (#[#[3, 20, 40, 70, 100], #[7, 40, 80, 140, 200], #[10, 60, 130, 230, 330],
     #[15, 85, 190, 330, 470], #[30, 160, 340, 600, 860], #[45, 300, 640, 1200, 2000]][i.val]!)[c.val]!

/-- `LEI9393:art.24:lin.3` a `lin.8`: faixa da area total (centesimos de hectare). -/
def faixa (a : Nat) : Fin 6 :=
  if a ≤ 5000 then 0 else if a ≤ 20000 then 1 else if a ≤ 50000 then 2
  else if a ≤ 100000 then 3 else if a ≤ 500000 then 4 else 5

/-- `LEI9393:art.10:par.1:inc.VI` (GU = util / aproveitavel) e `LEI9393:art.11:par.1` (sem area
aproveitavel, coluna "maior que 80"). -/
def coluna (util aprov : Nat) : Fin 5 :=
  if aprov = 0 then 0
  else if 80 * aprov < 100 * util then 0 else if 65 * aprov < 100 * util then 1
  else if 50 * aprov < 100 * util then 2 else if 30 * aprov < 100 * util then 3 else 4

/-- `LEI9393:art.11:par.2`: imposto nunca inferior a R$ 10,00. `LEI9393:art.11`: aliquota sobre todo o VTNt. -/
def imposto (aliq vtnt : Nat) : Nat := max 1000 (vtnt * aliq / 10000)

/-- `LEI9393:art.10:par.1:inc.III`: VTNt = VTN x area tributavel / area total. -/
def vtnt (vtn trib total : Nat) : Nat := vtn * trib / total

def itr (total trib aprov util vtn : Nat) : Nat :=
  imposto (tabela (faixa total) (coluna util aprov)) (vtnt vtn trib total)

theorem tabela_cresce_com_ociosidade : ∀ i : Fin 6, ∀ c d : Fin 5, c ≤ d → tabela i c ≤ tabela i d := by
  decide

end BrTaxChecks.Itr
