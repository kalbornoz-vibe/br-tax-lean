import BrTaxChecks.NaoCumulatividade
import BrTaxChecks.CreditoPresumido

namespace BrTaxChecks.ZFM_ALC

open BrTaxChecks.CreditoPresumido (mulBps absDif capRess aliq Tributo)
open BrTaxChecks.NaoCumulatividade (creditoUtilizavel)

/-!
Zona Franca de Manaus e Áreas de Livre Comércio (LC 214/2025, arts. 438 a 470; Decreto 12.955/2026,
arts. 432 a 556).

Convenções: valores em centavos, percentuais e alíquotas em basis points, IBS e CBS segregados
(art. 47, § 1º, I). Os percentuais legais ficam em bps: 7,5% = 750; 13,5% = 1350; 55% = 5500.

Pontos em que o texto legal difere da leitura corrente (a modelagem segue o texto):
* Art. 450, § 1º: o percentual de IBS (55%, 75%, 90,25%, 100%) depende da *categoria do bem*
  (consumo final, capital, intermediário, informática ou produto com crédito-estímulo de 100%), e
  não do "nível" do PPB. O PPB é condição de habilitação (art. 442, II), não gradua o percentual.
* Art. 444, § 4º, II (e 462, § 4º, II) não fixa prazo mínimo: a revenda ou a transferência para fora
  da área sempre obriga ao recolhimento. O prazo de 48 meses está no art. 443, § 2º, II (suspensão
  na importação por indústria incentivada) e, para o crédito presumido de entrada, a regra de
  estorno é a do art. 447, § 2º, II (465, § 2º, II).
* O art. 450 só gera presumido de IBS sobre o *saldo devedor* (§ 1º e § 6º, I); o de CBS (§ 2º)
  incide sobre o *valor da operação* (6% ou 2%), sem teto no débito.
* O art. 450 não contém cláusula de estorno por devolução ou por saída para fora da área; os arts.
  444, 447, 462 e 465 contêm.
-/

/-! ### Tipos -/

inductive Area where
  | zfm | alc
  deriving DecidableEq, Repr

/-- Procedência do bem (arts. 447, § 1º, e 465, § 1º) -/
inductive Origem where
  | sulSudeste   -- Sul e Sudeste, exceto Espírito Santo: 7,5%
  | demais       -- Norte, Nordeste, Centro-Oeste e Espírito Santo: 13,5%
  deriving DecidableEq, Repr

/-- Categoria do bem produzido (art. 450, § 1º, I a IV) -/
inductive Categoria where
  | consumoFinal | capital | intermediario | informatica
  deriving DecidableEq, Repr

/-- Destino final da cadeia: venda interna, exportação ou devolução parcial (bps) de C para I -/
inductive Destino where
  | domestico
  | exportacao
  | devolucao (bps : Nat)
  deriving DecidableEq, Repr

/-! ### Percentuais legais -/

/-- Arts. 447, § 1º, e 465, § 1º: presumido de IBS sobre o valor da aquisição com alíquota zero -/
def pctEntrada : Origem → Nat
  | .sulSudeste => 750
  | .demais     => 1350

/-- Art. 449, § 1º: presumido do bem intermediário entre indústrias incentivadas -/
def pctIntermediario449 : Nat := 750

/-- Art. 450, § 1º: percentual sobre o saldo devedor de IBS -/
def pctSaidaIbs : Categoria → Nat
  | .consumoFinal  => 5500
  | .capital       => 7500
  | .intermediario => 9025
  | .informatica   => 10000

/-- Art. 450, § 2º (ZFM): 6% na venda de produtos do art. 454, 2% nos demais casos. Art. 467,
§ 1º (ALC): 6% fixo. -/
def pctSaidaCbs (a : Area) (prod454 : Bool) : Nat :=
  match a with
  | .zfm => if prod454 then 600 else 200
  | .alc => 600

/-- Arts. 444, § 1º, e 462, § 1º: 50% da alíquota do IBS na importação para revenda presencial -/
def pctImportacao : Nat := 5000

/-- Arts. 446, § 1º, III, e 464, § 1º, III: IBS na entrada com 70% da alíquota -/
def pctEntradaAmazonas : Nat := 7000

/-- Alíquota efetiva após redução de alíquota do bem (bps de redução) -/
def aliqEf (r reducao : Nat) : Nat := r * (10000 - reducao) / 10000

/-- Presumido de IBS na saída (art. 450 na ZFM; as ALC não têm presumido de IBS na saída, art. 467 só
trata da CBS), sobre o saldo devedor `s` -/
def cpSaidaIbs (a : Area) (cat : Categoria) (s : Nat) : Nat :=
  match a with
  | .zfm => mulBps s (pctSaidaIbs cat)
  | .alc => 0

/-! ### 1. Suspensão, alíquota zero e manutenção de créditos do remetente (arts. 443, 445, 448) -/

inductive Suspensao where
  | suspensa | isenta | recolhida
  deriving DecidableEq, Repr

/-- Art. 443, §§ 2º e 3º: a suspensão converte-se em isenção quando o bem é consumido ou incorporado,
ou após a depreciação integral ou 48 meses no ativo imobilizado; a saída da ZFM antes disso obriga ao
recolhimento dos tributos suspensos. -/
def estado443 (consumido depreciado : Bool) (meses : Nat) (saiuFora : Bool) : Suspensao :=
  if consumido || depreciado || decide (48 ≤ meses) then .isenta
  else if saiuFora then .recolhida else .suspensa

/-- Art. 445, caput e § 1º: alíquota zero se o destinatário está habilitado (art. 442), é regular ou
optante do Simples, o bem é industrializado de origem nacional e não está vedado (arts. 441, 443, § 1º) -/
def aliqZero445 (habilitado regularOuSimples nacionalIndustrializado vedado : Bool) : Bool :=
  habilitado && regularOuSimples && nacionalIndustrializado && !vedado

/-- Art. 445, § 4º: sem comprovação do internamento o remetente recolhe o tributo que seria devido -/
def recolhe445_4 (aliqZero internamento : Bool) : Bool := aliqZero && !internamento

/-- Art. 445, § 2º: o remetente tem débito zero e mantém integralmente os créditos antecedentes -/
def saldoRemetente (creditos : Nat) : Int := Int.ofNat 0 - Int.ofNat creditos

/-- Art. 446: IBS de 70% da alíquota na entrada no Amazonas (destinatário não industrial), creditável
(§ 2º) pelo valor efetivamente pago -/
def ibsEntrada446 (v r : Nat) : Nat := mulBps (mulBps v r) pctEntradaAmazonas

/-- Crédito total do adquirente comercial habilitado na ZFM: IBS pago a 70% (art. 446, § 2º) mais
presumido do art. 447 -/
def creditoEntradaComercial (v r : Nat) (o : Origem) : Nat :=
  ibsEntrada446 v r + mulBps v (pctEntrada o)

/-! ### 2. Importação para revenda presencial (art. 444; ALC: art. 462) -/

/-- Art. 444, § 1º: presumido = 50% da alíquota do IBS aplicável na importação -/
def cp444 (v r : Nat) : Nat := mulBps (mulBps v r) pctImportacao

/-- Art. 444, § 4º, II: estorno pelo valor do presumido *apropriado* (alíquota da importação) -/
def estorno444Hist (v r0 frac : Nat) : Nat := mulBps (cp444 v r0) frac

/-- Leitura alternativa: presumido recalculado com a alíquota vigente no exercício da saída -/
def estorno444Recalc (v r1 frac : Nat) : Nat := mulBps (cp444 v r1) frac

/-! ### 3. Compensação e ressarcimento (arts. 452 e 468) -/

/-- Art. 452: o presumido só compensa o mesmo tributo (IBS com IBS, CBS com CBS) -/
def compensavel (cred deb : Tributo) : Bool := decide (cred = deb)

/-- Art. 452: o presumido não é ressarcível em dinheiro -/
def presumidoRessarcivel : Bool := false

/-- Art. 452, parágrafo único: 5 anos contados do primeiro dia do mês seguinte à apropriação -/
def utilizavelPresumido (mesApropriacao mesAtual : Nat) : Bool :=
  decide (mesAtual ≤ mesApropriacao + 60)

/-- Art. 450, § 3º, II / art. 441: não há presumido sem tributação na saída -/
def saidaElegivelPresumido (tributada vedado441 : Bool) : Bool := tributada && !vedado441

/-! ### Teoremas -/

theorem pctSaidaIbs_le (cat : Categoria) : pctSaidaIbs cat ≤ 10000 := by
  cases cat <;> decide

theorem pctSaidaIbs_informatica : pctSaidaIbs .informatica = 10000 := rfl

theorem pctSaidaIbs_intermediario : pctSaidaIbs .intermediario = 9025 := rfl

/-- O presumido de IBS da saída nunca excede o saldo devedor sobre o qual é calculado -/
theorem cpSaidaIbs_le_saldo (a : Area) (cat : Categoria) (s : Nat) : cpSaidaIbs a cat s ≤ s := by
  unfold cpSaidaIbs
  split
  · exact BrTaxChecks.CreditoPresumido.mulBps_le s _ (pctSaidaIbs_le cat)
  · exact Nat.zero_le _

/-- Nem mesmo com créditos que reduzem o saldo, o presumido excede o débito de IBS -/
theorem cpSaidaIbs_le_debito (cat : Categoria) (dI cred : Nat) :
    cpSaidaIbs .zfm cat (Int.ofNat dI - Int.ofNat cred).toNat ≤ dI := by
  have h := cpSaidaIbs_le_saldo .zfm cat (Int.ofNat dI - Int.ofNat cred).toNat
  have h2 : (Int.ofNat dI - Int.ofNat cred).toNat ≤ dI := by
    simp only [Int.ofNat_eq_coe]
    omega
  exact Nat.le_trans h h2

/-- As ALC não têm presumido de IBS na saída (art. 467 trata só da CBS) -/
theorem alc_sem_ibs_saida (cat : Categoria) (s : Nat) : cpSaidaIbs .alc cat s = 0 := rfl

/-- Com 100%, o saldo a recolher após o presumido é sempre zero -/
theorem pagavel_100 (s : Nat) : s - mulBps s 10000 = 0 := by
  unfold mulBps
  rw [Nat.mul_div_cancel _ (by decide : 0 < 10000)]
  exact Nat.sub_self s

/-- Com 100%, o presumido de entrada (art. 447) e qualquer crédito que reduza o saldo devedor
não mudam o valor pago: o benefício marginal é nulo -/
theorem cp447_ineficaz_100 (s x : Nat) :
    (s - x) - mulBps (s - x) 10000 = s - mulBps s 10000 := by
  rw [pagavel_100, pagavel_100]

/-- Mesmo prazo do art. 54 -/
theorem prazo_presumido_igual_art54 (a b : Nat) :
    utilizavelPresumido a b = creditoUtilizavel a b := rfl

theorem presumido_sem_ressarcimento : presumidoRessarcivel = false := rfl

theorem compensacao_segregada : compensavel .ibs .cbs = false ∧ compensavel .cbs .ibs = false := by
  decide

theorem conversao_48_meses (c d : Bool) (m : Nat) (f : Bool) (h : 48 ≤ m) :
    estado443 c d m f = .isenta := by
  simp [estado443, h]

theorem saida_antes_da_conversao :
    estado443 false false 12 true = .recolhida := by decide

/-- O remetente da operação com alíquota zero fica com saldo credor igual aos créditos mantidos -/
theorem remetente_saldo_credor (c : Nat) : saldoRemetente c ≤ 0 := by
  unfold saldoRemetente
  simp only [Int.ofNat_eq_coe]
  omega

/-- Sem variação de alíquota, o estorno recalculado coincide com o apropriado -/
theorem estorno444_mesma_aliquota (v r frac : Nat) :
    estorno444Hist v r frac = estorno444Recalc v r frac := rfl

/-- O estorno do presumido de entrada (art. 447, § 2º, II) não depende da alíquota do IBS -/
def estorno447 (v pct frac : Nat) : Nat := mulBps (mulBps v pct) frac

theorem cp444_eh_metade (v r : Nat) : cp444 v r = mulBps (mulBps v r) 5000 := rfl

/-- Com redução de 60% da alíquota, o presumido de CBS de 6% excede o débito (8,8% × 40% = 3,52%) -/
theorem cbs_presumido_excede_debito_reduzido :
    mulBps 10000 (aliqEf 880 6000) < mulBps 10000 (pctSaidaCbs .zfm true) := by decide

/-- O presumido de CBS de 2% fica abaixo do débito com redução de 60% -/
theorem cbs_2pct_cabe_reduzido :
    mulBps 10000 (pctSaidaCbs .zfm false) ≤ mulBps 10000 (aliqEf 880 6000) := by decide

/-! ### 4. Busca combinatória: F (fora da ZFM) → I (indústria incentivada) → C (comercial fora)
→ consumo, exportação ou devolução

F vende a I com alíquota zero (art. 445) e mantém os créditos (§ 2º). I apropria o presumido de
entrada (art. 447, IBS) e o de saída (art. 450, IBS sobre o saldo devedor; CBS sobre o valor), e vende a
C, que apropria o crédito integral pelo valor destacado (art. 450, § 4º). A carga nominal da cadeia
é o tributo sobre a venda final (`aliqEf × v2`); a arrecadação líquida é o que o Fisco retém depois de
todas as compensações e ressarcimentos (créditos financeiros sempre ressarcíveis; presumidos só
compensáveis, art. 452, no limite mais favorável, como em `CreditoPresumido.capRess`). -/

structure Cenario where
  area        : Area
  origem      : Origem
  cat         : Categoria
  prod454     : Bool
  v0          : Nat    -- venda de F para I
  insF        : Nat    -- insumos de F (bps de v0)
  insI        : Nat    -- outros insumos de I (bps de v0)
  m1          : Nat    -- margem de I (bps)
  m2          : Nat    -- margem de C (bps)
  reducao     : Nat    -- redução de alíquota do bem na saída (bps)
  r0          : Nat    -- alíquota de IBS no exercício da operação
  r1          : Nat    -- alíquota de IBS no exercício seguinte
  destino     : Destino
  revendeFora : Nat    -- parcela dos bens de F revendida ou transferida para fora da área (bps)
  deriving Repr

structure Fluxo where
  cF      : Nat  -- crédito financeiro mantido pelo remetente (art. 445, § 2º)
  ci      : Nat  -- crédito financeiro de I
  cp447   : Nat  -- presumido de entrada, líquido de estorno
  cp450   : Nat  -- presumido de saída
  dup     : Nat  -- novo presumido sobre bem devolvido e revendido
  dI      : Nat  -- débito de I
  s0      : Nat  -- saldo devedor antes dos presumidos
  pagI    : Nat  -- saldo a recolher de I
  saldoI  : Nat  -- saldo a recuperar de I
  trav    : Nat  -- parcela do saldo que só pode compensar (art. 452) e não tem débito para absorver
  nominal : Nat  -- carga nominal da cadeia
  receita : Int  -- arrecadação líquida da cadeia
  deriving Repr

def fluxo (c : Cenario) (t : Tributo) : Fluxo :=
  let r0 := match t with | .ibs => c.r0 | .cbs => aliq .cbs
  let r1 := match t with | .ibs => c.r1 | .cbs => aliq .cbs
  let re0 := aliqEf r0 c.reducao
  let re1 := aliqEf r1 c.reducao
  let v1 := c.v0 + mulBps c.v0 c.m1
  let v2 := v1 + mulBps v1 c.m2
  let own := 10000 - min c.revendeFora 10000
  let cF := mulBps (mulBps c.v0 c.insF) r0
  let ci := mulBps (mulBps c.v0 c.insI) r0
  let cp447b := match t with | .ibs => mulBps c.v0 (pctEntrada c.origem) | .cbs => 0
  let cp447 := cp447b - mulBps cp447b c.revendeFora
  let dI := mulBps v1 re0
  let s0 := dI - ci
  let sPos : Nat := (Int.ofNat dI - Int.ofNat (ci + cp447)).toNat
  let b := match c.destino with | .devolucao b => min b 10000 | _ => 0
  let cp450 :=
    match t with
    | .ibs => mulBps (cpSaidaIbs c.area c.cat sPos) own
    | .cbs => mulBps (mulBps v1 own) (pctSaidaCbs c.area c.prod454)
  let n := cp447 + cp450
  let sg : Int := Int.ofNat dI - Int.ofNat (ci + n)
  let saldoI := (-sg).toNat
  let ress := if saldoI > 0 then capRess ci n dI else 0
  let dI3 := mulBps (mulBps v1 b) re1
  let dup :=
    match t with
    | .ibs => mulBps (cpSaidaIbs c.area c.cat dI3) own
    | .cbs => mulBps (mulBps (mulBps v1 b) own) (pctSaidaCbs c.area c.prod454)
  let nominal : Nat :=
    match c.destino with
    | .domestico   => mulBps v2 re0
    | .exportacao  => 0
    | .devolucao _ => mulBps (v2 - mulBps v2 b) re0 + mulBps (mulBps v2 b) re1
  let trav := saldoI - ress
  { cF, ci, cp447, cp450, dup, dI, s0, pagI := sg.toNat, saldoI, trav, nominal
    receita := Int.ofNat nominal - Int.ofNat (cp447 + cp450 + dup) + Int.ofNat trav }

structure RelT where
  total    : Nat := 0
  lit      : Array Nat := #[0, 0, 0]  -- presumidos + créditos financeiros > carga nominal (dom, exp, dev)
  pur      : Array Nat := #[0, 0, 0]  -- só os presumidos > carga nominal
  neg      : Array Nat := #[0, 0, 0]  -- arrecadação líquida da cadeia < 0
  maxRazao : Array Nat := #[0, 0, 0]  -- maior presumido / carga nominal (bps)
  trav     : Nat := 0
  travInfo : Nat := 0                 -- travamento com IBS, ZFM e percentual de 100%
  travCbs  : Nat := 0
  maxTrav  : Nat := 0
  margNom  : Array Nat := #[0, 0, 0, 0]
  margVal  : Array Nat := #[0, 0, 0, 0]
  dup      : Nat := 0
  maxDup   : Nat := 0
  exemplos : List String := []
  deriving Repr

def addEx (r : RelT) (tag s : String) : RelT :=
  if r.exemplos.any (·.startsWith tag) then r
  else { r with exemplos := r.exemplos ++ [s!"{tag}: {s}"] }

def destIdx : Destino → Nat
  | .domestico => 0
  | .exportacao => 1
  | .devolucao _ => 2

def catIdx : Categoria → Nat
  | .consumoFinal => 0
  | .capital => 1
  | .intermediario => 2
  | .informatica => 3

def acumula (r : RelT) (c : Cenario) (t : Tributo) (k : Fluxo) : RelT := Id.run do
  let mut r := { r with total := r.total + 1 }
  let i := destIdx c.destino
  -- presumido efetivo: o travado (sem débito para absorver) não chega a ser usado
  let cp := k.cp447 + k.cp450 + k.dup - k.trav
  let cf := k.cF + k.ci
  let tag := s!"{repr t}"
  if cp + cf > k.nominal then
    r := { r with lit := r.lit.modify i (· + 1) }
    r := addEx r s!"lit[{i}]{tag}" s!"{repr c} cp={cp} cf={cf} N={k.nominal}"
  if cp > k.nominal then
    r := { r with pur := r.pur.modify i (· + 1) }
    r := addEx r s!"pur[{i}]{tag}" s!"{repr c} cp={cp} N={k.nominal} receita={k.receita}"
  if k.receita < 0 then
    r := { r with neg := r.neg.modify i (· + 1) }
  if k.nominal > 0 then
    let z := cp * 10000 / k.nominal
    if z > r.maxRazao[i]! then
      r := { r with maxRazao := r.maxRazao.set! i z }
  if k.trav > 0 then
    r := { r with trav := r.trav + 1, maxTrav := Nat.max r.maxTrav k.trav }
    r := addEx r s!"trav{tag}" s!"{repr c} trav={k.trav} cp447={k.cp447} cp450={k.cp450} dI={k.dI}"
    if t == .cbs then
      r := { r with travCbs := r.travCbs + 1 }
    if t == .ibs && c.area == .zfm && c.cat == .informatica then
      r := { r with travInfo := r.travInfo + 1 }
      r := addEx r "travInfo" s!"{repr c} trav={k.trav} cp447={k.cp447} dI={k.dI} ci={k.ci}"
  if t == .ibs && c.area == .zfm && k.cp447 > 0 && k.s0 ≥ k.cp447 then
    let j := catIdx c.cat
    r := { r with margNom := r.margNom.modify j (· + k.cp447)
                  margVal := r.margVal.modify j (· + mulBps k.cp447 (10000 - pctSaidaIbs c.cat)) }
  if k.dup > 0 then
    r := { r with dup := r.dup + 1, maxDup := Nat.max r.maxDup k.dup }
    r := addEx r s!"dup{tag}" s!"{repr c} dup={k.dup} cp450={k.cp450}"
  return r

def busca : RelT × RelT := Id.run do
  let mut ri : RelT := {}
  let mut rc : RelT := {}
  for area in [Area.zfm, .alc] do
   for origem in [Origem.sulSudeste, .demais] do
    for cat in [Categoria.consumoFinal, .capital, .intermediario, .informatica] do
     for prod454 in [true, false] do
      for insF in [0, 3000] do
       for insI in [0, 3000, 6000] do
        for m1 in [0, 2000] do
         for m2 in [0, 2000] do
          for reducao in [0, 3000, 6000] do
           for (r0, r1) in [(1770, 1770), (1770, 1850), (1770, 1700)] do
            for destino in [Destino.domestico, .exportacao, .devolucao 2500, .devolucao 10000] do
             for rv in [0, 5000] do
              let c : Cenario :=
                { area, origem, cat, prod454, v0 := 12345, insF, insI, m1, m2, reducao, r0, r1
                  destino, revendeFora := rv }
              ri := acumula ri c .ibs (fluxo c .ibs)
              rc := acumula rc c .cbs (fluxo c .cbs)
  return (ri, rc)

#eval show IO Unit from do
  let (ri, rc) := busca
  IO.println "== IBS =="
  IO.println (repr ri)
  IO.println "== CBS =="
  IO.println (repr rc)

/-! ### 5. Busca: estorno por saída da área e variação de alíquota entre exercícios

Compara três estornos/recolhimentos com a alíquota do exercício da operação (`r0`) e a do exercício do
evento (`r1`): art. 444, § 4º (presumido da importação), art. 445, § 4º (tributo que seria devido sem
a alíquota zero, 120 dias do documento prorrogáveis a 210, Decreto, art. 529, §§ 6º e 7º) e art. 447,
§ 2º (presumido de entrada, calculado sobre o valor, sem alíquota). -/

structure RelEst where
  total        : Nat := 0
  div444       : Nat := 0
  maxDif444    : Nat := 0
  sobra444     : Nat := 0   -- recalculado > apropriado (r1 > r0): cobra mais do que o crédito concedido
  falta444     : Nat := 0   -- recalculado < apropriado (r1 < r0): devolve menos presumido do que usou
  mesmaAliq444 : Nat := 0   -- divergência com r0 = r1 (arredondamento)
  div445       : Nat := 0
  maxDif445    : Nat := 0
  div447       : Nat := 0
  maxDif447    : Nat := 0
  exemplos     : List String := []
  deriving Repr

def buscaEstorno : RelEst := Id.run do
  let mut r : RelEst := {}
  for v in [99, 12345, 99999, 1000000] do
   for r0 in [1700, 1770, 1850] do
    for r1 in [1700, 1770, 1850] do
     for frac in [1, 2500, 3333, 5000, 10000] do
      for o in [Origem.sulSudeste, .demais] do
       r := { r with total := r.total + 1 }
       let h := estorno444Hist v r0 frac
       let n := estorno444Recalc v r1 frac
       if h != n then
         r := { r with div444 := r.div444 + 1, maxDif444 := Nat.max r.maxDif444 (absDif h n) }
         if n > h then r := { r with sobra444 := r.sobra444 + 1 }
         else r := { r with falta444 := r.falta444 + 1 }
         if r0 == r1 then r := { r with mesmaAliq444 := r.mesmaAliq444 + 1 }
         if r.exemplos.length < 2 then
           r := { r with exemplos := r.exemplos ++
             [s!"444: v={v} r0={r0} r1={r1} frac={frac} hist={h} recalc={n}"] }
       let h5 := mulBps (mulBps v r0) frac
       let n5 := mulBps (mulBps v r1) frac
       if h5 != n5 then
         r := { r with div445 := r.div445 + 1, maxDif445 := Nat.max r.maxDif445 (absDif h5 n5) }
       let h7 := estorno447 v (pctEntrada o) frac
       let n7 := mulBps (mulBps v frac) (pctEntrada o)
       if h7 != n7 then
         r := { r with div447 := r.div447 + 1, maxDif447 := Nat.max r.maxDif447 (absDif h7 n7) }
  return r

#eval buscaEstorno

/-- Prazo de 120 dias do documento fiscal (210 com prorrogação) cruza o exercício? Meses de 30 dias. -/
def cruzaExercicio (mesEmissao prazoDias : Nat) : Bool :=
  decide ((mesEmissao - 1) * 30 + prazoDias > 360)

#eval show IO Unit from do
  IO.println "Meses de emissão cujo prazo de internamento (art. 445, § 4º) cruza o exercício:"
  IO.println s!"  120 dias: {(List.range 12).map (· + 1) |>.filter (cruzaExercicio · 120)}"
  IO.println s!"  210 dias: {(List.range 12).map (· + 1) |>.filter (cruzaExercicio · 210)}"

/-! ### 6. Crédito de entrada do adquirente comercial habilitado na ZFM (arts. 446 e 447)

O IBS pago a 70% é creditável (art. 446, § 2º) e o presumido do art. 447 soma-se a ele: razão entre o
crédito total e o IBS nominal da operação (bps). -/

#eval show IO Unit from do
  for o in [Origem.sulSudeste, .demais] do
    let v := 1000000
    let c := creditoEntradaComercial v 1770 o
    let nominal := mulBps v 1770
    IO.println s!"{repr o}: crédito={c} IBS nominal={nominal} razão={c * 10000 / nominal} bps"

end BrTaxChecks.ZFM_ALC
