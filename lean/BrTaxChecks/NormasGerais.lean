namespace BrTaxChecks.NormasGerais

/-!
Normas gerais: prazos de decadência e teto da multa de ofício (CTN, com a LC 236/2026),
multa de mora (Lei 9.430/1996) e anterioridade (CF, art. 150, III, b e c).

Datas de decadência são chaves `ano*10000 + mês*100 + dia` (somar 5 anos = somar 50000; feriados e 29/2 ignorados).
Anterioridade em `ano*365 + dia do ano` (sem bissexto). Percentuais em pontos-base (10000 = 100%).
-/

def data (a m d : Nat) : Nat := a * 10000 + m * 100 + d

/-- `CTN:art.150:par.4` e `CTN:art.150:par.6`: 5 anos do fato gerador. -/
def termo150 (fg : Nat) : Nat := fg + 50000

/-- `CTN:art.173:inc.I`: 5 anos do 1º dia do exercicio seguinte aquele em que o lancamento poderia ter sido
efetuado (`exLanc`). -/
def termo173 (exLanc : Nat) : Nat := data (exLanc + 1) 1 1 + 50000

/-- `LEI9430:art.61` (0,33% ao dia) e `LEI9430:art.61:par.2` (teto de 20%). -/
def moraBps (dias : Nat) : Nat := min (33 * dias) 2000

/-- `CTN:art.113-A:par.1`: 75%, 100% (fraude, sonegacao ou conluio), 150% (reincidencia). -/
def tetoCtn (fraude reincidente : Bool) : Nat :=
  if reincidente then 15000 else if fraude then 10000 else 7500

def dia (ano d : Nat) : Nat := ano * 365 + d

/-- `CF88:art.150:inc.III:al.b`. -/
def anual (ano : Nat) : Nat := dia (ano + 1) 1

/-- `CF88:art.150:inc.III:al.c` e `CF88:art.195:par.6`. -/
def nonagesimal (ano d : Nat) : Nat := dia ano d + 90

/-- Regra geral. IR e excecao so a alinea c (`CF88:art.150:par.1`); contribuicoes so tem a noventena. -/
def geral (ano d : Nat) : Nat := max (anual ano) (nonagesimal ano d)

end BrTaxChecks.NormasGerais
