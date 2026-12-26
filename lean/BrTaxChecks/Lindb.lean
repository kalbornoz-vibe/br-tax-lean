namespace BrTaxChecks.Lindb

/-!
LINDB (Decreto-Lei 4.657/1942) e as regras do CTN que a deslocam em materia tributaria.

O modulo confere conflitos alegados entre normas e o canone aplicavel. Em materia tributaria o CTN vem
primeiro: `CTN:art.101` manda aplicar as regras gerais de vigencia "ressalvado o previsto neste Capitulo" e
`CTN:art.107` manda interpretar "conforme o disposto neste Capitulo". A LINDB cobre o que sobra.

A LINDB nao traz o criterio hierarquico: ele vem da Constituicao e, para os decretos, de `CTN:art.99`.
Especialidade, incompatibilidade, identidade de materia e de sujeitos sao juizos de quem interpreta. Entram como
dado declarado, para que o revisor possa discorda-los um a um; o modelo so garante o que decorre deles.

Datas como `ano*10000 + mes*100 + dia`, salvo na secao 1 (dias corridos).
-/

/-! ### 1. Vigencia: LINDB art. 1 -/

/-- `DEL4657:art.1` (45 dias, salvo disposicao contraria) e `DEL4657:art.1:par.3` (republicacao para correcao antes
da vigencia reinicia o prazo). Dias corridos; a contagem fina de LC 95, art. 8, § 1, nao e modelada.
`DEL4657:art.1:par.4`: correcao de lei ja em vigor e lei nova, logo nao move o inicio da original. -/
def inicioVigencia (publicacao : Nat) (clausula : Option Nat) (correcao : Option Nat) : Nat :=
  let prazo := clausula.getD 45
  match correcao with
  | some c => if publicacao ≤ c ∧ c < publicacao + prazo then c + prazo else publicacao + prazo
  | none => publicacao + prazo

/-- Corrigir a lei antes da vigencia adia o inicio exatamente pelos dias entre as duas publicacoes. -/
theorem correcao_na_vacatio_adia (p c k : Nat) (h1 : p ≤ c) (h2 : c < p + k) :
    inicioVigencia p (some k) (some c) = inicioVigencia p (some k) none + (c - p) := by
  simp [inicioVigencia, h1, h2]; omega

/-- Corrigir depois da vigencia nao desloca o inicio da lei original. -/
theorem correcao_posterior_nao_adia (p c k : Nat) (h : p + k ≤ c) :
    inicioVigencia p (some k) (some c) = inicioVigencia p (some k) none := by
  have : ¬ c < p + k := by omega
  simp [inicioVigencia, this]

/-! ### 2. Conflito entre duas normas: LINDB art. 2, hierarquia e reserva de lei complementar -/

inductive Nivel | constituicao | leiComplementar | lei | decreto | ato
  deriving DecidableEq, Repr

inductive Lado | a | b
  deriving DecidableEq, Repr

def Lado.outro : Lado → Lado | .a => .b | .b => .a

structure Norma where
  nivel : Nivel
  publicacao : Nat
  inicio : Nat
  fim : Option Nat := none
  deriving Repr

/-- Duas normas e o que se afirma sobre a relacao entre elas. -/
structure Par where
  a : Norma
  b : Norma
  mesmaMateria : Bool
  mesmosSujeitos : Bool
  /-- cumprir uma impede cumprir a outra -/
  incompativeis : Bool
  /-- qual delas e especial em relacao a outra -/
  especial : Option Lado := none
  /-- qual declara expressamente a revogacao da outra -/
  revogaExpressa : Option Lado := none
  /-- qual regula inteiramente a materia da outra -/
  regulaInteira : Option Lado := none
  /-- a Constituicao reserva a materia a lei complementar -/
  reservada : Bool := false
  /-- a propria lei complementar admite alteracao por lei ordinaria (ex.: LC 123, art. 86) -/
  aberta : Bool := false
  deriving Repr

/-- Pontos em que a doutrina diverge. O modelo nao escolhe: calcula em todas as leituras. -/
structure Leitura where
  /-- lei complementar prevalece sobre a ordinaria mesmo fora da materia reservada -/
  lcSempreSuperior : Bool
  /-- a lei especial anterior resiste a geral posterior incompativel -/
  especialidadeAntes : Bool
  deriving DecidableEq, Repr

def leituras : List Leitura := [⟨false, true⟩, ⟨false, false⟩, ⟨true, true⟩, ⟨true, false⟩]

inductive Criterio | vigencia | revogacao | hierarquia | especialidade | cronologia
  deriving DecidableEq, Repr

inductive Resultado
  | prevalece (quem : Lado) (criterio : Criterio)
  /-- `DEL4657:art.2:par.2`: disposicoes "a par das ja existentes"; as duas se aplicam. -/
  | convivem
  | nenhumaVigente
  /-- nenhum criterio resolve: abre-se a ponderacao de principios -/
  | antinomiaReal
  deriving DecidableEq, Repr

def Resultado.troca : Resultado → Resultado
  | .prevalece q c => .prevalece q.outro c
  | r => r

/-- `CTN:art.99`: o decreto se restringe ao alcance da lei. `CF88:art.146`: reserva de lei complementar. -/
def grau (l : Leitura) (p : Par) : Nivel → Nat
  | .constituicao => 4
  | .leiComplementar => if p.reservada || (l.lcSempreSuperior && !p.aberta) then 3 else 2
  | .lei => 2
  | .decreto => 1
  | .ato => 0

def Norma.vige (n : Norma) (t : Nat) : Bool :=
  decide (n.inicio ≤ t) && (match n.fim with | some f => decide (t < f) | none => true)

/-- `DEL4657:art.2:par.1`, duas das tres formas de revogacao: declaracao expressa e regulacao inteira da materia.
A terceira (incompatibilidade) e o criterio cronologico de `resolver`. So revoga quem e posterior e tem grau
suficiente. `gx gy px py`: graus e publicacoes da revogadora e da revogada. -/
def revoga (declarada : Bool) (gx gy px py : Nat) : Bool := declarada && decide (gy ≤ gx) && decide (py < px)

def declara (p : Par) (x : Lado) : Bool := p.revogaExpressa == some x || p.regulaInteira == some x

/-- Ordem dos criterios. `va vb`: em vigor na data; `da db`: declara revogar a outra; `inc`: ha incompatibilidade
sobre a mesma materia e os mesmos sujeitos; `ea`: especialidade antes da cronologia; `ga gb`: graus; `pa pb`:
publicacoes; `e`: qual e a especial. -/
def nucleo (va vb da db inc ea : Bool) (ga gb pa pb : Nat) (e : Option Lado) : Resultado :=
  if !va && !vb then .nenhumaVigente
  else if !vb then .prevalece .a .vigencia
  else if !va then .prevalece .b .vigencia
  else if revoga da ga gb pa pb then .prevalece .a .revogacao
  else if revoga db gb ga pb pa then .prevalece .b .revogacao
  else if !inc then .convivem
  else if gb < ga then .prevalece .a .hierarquia
  else if ga < gb then .prevalece .b .hierarquia
  else if e.isSome && (ea || pa == pb) then .prevalece (e.getD .a) .especialidade
  else if pa < pb then .prevalece .b .cronologia
  else if pb < pa then .prevalece .a .cronologia
  else .antinomiaReal

/-- Os tres requisitos da antinomia. -/
def Par.antinomia (p : Par) : Bool := p.mesmaMateria && p.mesmosSujeitos && p.incompativeis

/-- Resultado do conflito para fato ocorrido na data `t`. -/
def resolver (l : Leitura) (t : Nat) (p : Par) : Resultado :=
  nucleo (p.a.vige t) (p.b.vige t) (declara p .a) (declara p .b) p.antinomia l.especialidadeAntes
    (grau l p p.a.nivel) (grau l p p.b.nivel) p.a.publicacao p.b.publicacao p.especial

def Par.troca (p : Par) : Par :=
  { p with a := p.b, b := p.a, especial := p.especial.map Lado.outro,
           revogaExpressa := p.revogaExpressa.map Lado.outro, regulaInteira := p.regulaInteira.map Lado.outro }

theorem declara_troca (p : Par) (x : Lado) : declara p.troca x = declara p x.outro := by
  cases p with
  | mk a b m s i e r g rv ab =>
    cases r with
    | none => cases g with
      | none => rfl
      | some g => cases g <;> cases x <;> rfl
    | some r => cases g with
      | none => cases r <;> cases x <;> rfl
      | some g => cases r <;> cases g <;> cases x <;> rfl

theorem nucleo_troca (va vb da db inc ea : Bool) (ga gb pa pb : Nat) (e : Option Lado) :
    nucleo vb va db da inc ea gb ga pb pa (e.map Lado.outro) = (nucleo va vb da db inc ea ga gb pa pb e).troca := by
  have hb : (pb == pa) = (pa == pb) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact ⟨Eq.symm, Eq.symm⟩
  unfold nucleo revoga
  rw [hb]
  -- Reduz cada comparacao a um valor de verdade e confere caso a caso.
  have hs : ∀ x y : Nat, (x < y ∧ ¬ y < x ∧ x ≤ y ∧ ¬ y ≤ x ∧ (x == y) = false) ∨
      (x = y) ∨ (¬ x < y ∧ y < x ∧ ¬ x ≤ y ∧ y ≤ x ∧ (x == y) = false) := by
    intro x y
    rcases Nat.lt_trichotomy x y with h | h | h
    · exact .inl ⟨h, by omega, by omega, by omega, by simp; omega⟩
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨by omega, h, by omega, by omega, by simp; omega⟩)
  rcases hs ga gb with ⟨g1, g2, g3, g4, _⟩ | g | ⟨g1, g2, g3, g4, _⟩ <;>
  rcases hs pa pb with ⟨k1, k2, k3, k4, k5⟩ | k | ⟨k1, k2, k3, k4, k5⟩ <;>
  (try subst g) <;> (try subst k) <;>
  simp only [*, Nat.lt_irrefl, Nat.le_refl, beq_self_eq_true, decide_true, decide_false, if_true, if_false] <;>
  cases va <;> cases vb <;> cases da <;> cases db <;> cases inc <;> cases ea <;>
  rcases e with _ | _ | _ <;> rfl

/-- A ordem em que as partes apresentam as normas nao muda qual prevalece. -/
theorem ordem_de_apresentacao_nao_importa (l : Leitura) (t : Nat) (p : Par) :
    resolver l t p.troca = (resolver l t p).troca := by
  have hg : ∀ n, grau l p.troca n = grau l p n := by intro n; cases n <;> rfl
  unfold resolver
  rw [hg, hg, declara_troca, declara_troca]
  exact nucleo_troca ..

/-- Entre normas em vigor, a de grau inferior nunca prevalece, nem por ser posterior, especial ou expressa. -/
theorem inferior_nunca_prevalece (l : Leitura) (t : Nat) (p : Par) (c : Criterio)
    (va : p.a.vige t = true) (vb : p.b.vige t = true)
    (h : grau l p p.a.nivel < grau l p p.b.nivel) : resolver l t p ≠ .prevalece .a c := by
  have h1 : ¬ grau l p p.b.nivel ≤ grau l p p.a.nivel := by omega
  have h2 : ¬ grau l p p.b.nivel < grau l p p.a.nivel := by omega
  unfold resolver nucleo revoga
  simp only [va, vb, h1, h2, h, decide_false, Bool.and_false, Bool.false_and, Bool.not_true, if_true]
  simp only [Bool.false_eq_true, if_false]
  split
  · simp
  · split <;> simp

/-- `CTN:art.99`. Decreto incompativel com lei em vigor perde em qualquer leitura e em qualquer data. -/
theorem decreto_contra_lei_perde (l : Leitura) (t : Nat) (p : Par)
    (na : p.a.nivel = .decreto) (nb : p.b.nivel = .lei ∨ p.b.nivel = .leiComplementar)
    (va : p.a.vige t = true) (vb : p.b.vige t = true) (h : p.antinomia = true) :
    ∃ c, resolver l t p = .prevalece .b c := by
  have h0 : grau l p p.a.nivel = 1 := by rw [na]; rfl
  have h1 : 1 < grau l p p.b.nivel := by rcases nb with nb | nb <;> rw [nb] <;> simp only [grau] <;> (try split) <;> omega
  have h2 : ¬ grau l p p.b.nivel < 1 := by omega
  have h3 : ¬ grau l p p.b.nivel ≤ 1 := by omega
  unfold resolver nucleo
  rw [h0]
  have hr : revoga (declara p .a) 1 (grau l p p.b.nivel) p.a.publicacao p.b.publicacao = false := by simp [revoga, h3]
  cases hs : revoga (declara p .b) (grau l p p.b.nivel) 1 p.b.publicacao p.a.publicacao
  · exact ⟨.hierarquia, by simp [va, vb, hr, h, h1, h2]⟩
  · exact ⟨.revogacao, by simp [va, vb, hr]⟩

/-- `DEL4657:art.2:par.2`. Sem os tres requisitos (materia, sujeitos, incompatibilidade) e sem revogacao declarada,
nao ha o que resolver: as duas normas se aplicam. -/
theorem sem_antinomia_convivem (l : Leitura) (t : Nat) (p : Par)
    (va : p.a.vige t = true) (vb : p.b.vige t = true) (da : declara p .a = false) (db : declara p .b = false)
    (h : p.antinomia = false) : resolver l t p = .convivem := by
  unfold resolver nucleo; simp [va, vb, da, db, revoga, h]

/-- Lei especial anterior x geral posterior incompativel, mesmo grau: o resultado se inverte conforme a leitura.
E a "antinomia de segundo grau"; o texto da LINDB (art. 2, §§ 1 e 2) admite as duas. -/
def especialAnteriorGeralPosterior : Par :=
  { a := ⟨.lei, 20000101, 20000101, none⟩, b := ⟨.lei, 20200101, 20200101, none⟩,
    mesmaMateria := true, mesmosSujeitos := true, incompativeis := true, especial := some .a }

theorem contraexemplo_antinomia_de_segundo_grau :
    resolver ⟨false, true⟩ 20260101 especialAnteriorGeralPosterior = .prevalece .a .especialidade ∧
    resolver ⟨false, false⟩ 20260101 especialAnteriorGeralPosterior = .prevalece .b .cronologia := by decide

/-- Quem prevalece, em cada leitura. -/
def vencedor : Resultado → Option Lado
  | .prevalece q _ => some q
  | _ => none

/-- O resultado e robusto quando nao depende da leitura adotada. -/
def robusto (t : Nat) (p : Par) : Bool :=
  leituras.all fun l => decide (vencedor (resolver l t p) = vencedor (resolver ⟨false, true⟩ t p))

/-- `leituras` esgota as combinacoes: resultado robusto vale para qualquer leitura. -/
theorem robusto_vale_para_toda_leitura (t : Nat) (p : Par) (h : robusto t p = true) (l l' : Leitura) :
    vencedor (resolver l t p) = vencedor (resolver l' t p) := by
  simp only [robusto, leituras, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  rcases l with ⟨_ | _, _ | _⟩ <;> rcases l' with ⟨_ | _, _ | _⟩ <;> simp [h1, h2, h3, h4]

/-! ### 3. Tres ou mais normas: comparar aos pares pode dar volta -/

/-- Prevalece quem vence todas as outras. `vence i j`: a norma `i` prevalece sobre `j`. -/
def vencedoras (vence : Nat → Nat → Bool) (ns : List Nat) : List Nat :=
  ns.filter fun i => ns.all fun j => i == j || vence i j

/-- Se vencer exclui ser vencido, ha no maximo uma vencedora. -/
theorem vencedora_unica (vence : Nat → Nat → Bool) (ns : List Nat)
    (hv : ∀ i j, vence i j = true → vence j i = false) (i j : Nat)
    (hi : i ∈ vencedoras vence ns) (hj : j ∈ vencedoras vence ns) : i = j := by
  simp only [vencedoras, List.mem_filter, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hi hj
  rcases hi.2 j hj.1 with h | h
  · exact h
  · rcases hj.2 i hi.1 with k | k
    · exact k.symm
    · rw [hv i j h] at k; cases k

/-- O conjunto de vencedoras nao depende da ordem em que as normas sao listadas. -/
theorem vencedoras_independem_da_ordem (vence : Nat → Nat → Bool) (ns ms : List Nat)
    (h : ∀ i, i ∈ ns ↔ i ∈ ms) (i : Nat) : i ∈ vencedoras vence ns ↔ i ∈ vencedoras vence ms := by
  simp only [vencedoras, List.mem_filter, List.all_eq_true]
  constructor
  · intro hi; exact ⟨(h i).1 hi.1, fun j hj => hi.2 j ((h j).2 hj)⟩
  · intro hi; exact ⟨(h i).2 hi.1, fun j hj => hi.2 j ((h j).1 hj)⟩

/-- Metodo sequencial: compara a vencedora ate aqui com a proxima. -/
def torneio (vence : Nat → Nat → Bool) : List Nat → Option Nat
  | [] => none
  | n :: ns => some (ns.foldl (fun atual j => if vence j atual then j else atual) n)

/-- Tres leis: 0 (2000, especial so em relacao a 1), 1 (2010) e 2 (2005). Pares calculados por `resolver`. -/
def tresLeis (i : Nat) : Norma :=
  match i with
  | 0 => ⟨.lei, 20000101, 20000101, none⟩
  | 1 => ⟨.lei, 20100101, 20100101, none⟩
  | _ => ⟨.lei, 20050101, 20050101, none⟩

def venceTres (i j : Nat) : Bool :=
  let esp : Option Lado := if i == 0 && j == 1 then some .a else if i == 1 && j == 0 then some .b else none
  let p : Par := { a := tresLeis i, b := tresLeis j, mesmaMateria := true, mesmosSujeitos := true,
                   incompativeis := true, especial := esp }
  decide (vencedor (resolver ⟨false, true⟩ 20260101 p) = some .a)

/-- 0 vence 1 (especialidade), 1 vence 2 (cronologia) e 2 vence 0 (cronologia). Quem compara em sequencia escolhe
a vencedora ao escolher a ordem; o modelo devolve antinomia real (lista vazia). -/
theorem contraexemplo_ordem_escolhe_vencedora :
    torneio venceTres [0, 1, 2] = some 2 ∧ torneio venceTres [1, 2, 0] = some 0 ∧
    torneio venceTres [2, 0, 1] = some 1 ∧ vencedoras venceTres [0, 1, 2] = [] := by decide

/-! ### 4. Repristinacao: LINDB art. 2, § 3 -/

inductive Evento
  | revoga (alvo : Nat)
  /-- "Salvo disposicao em contrario": so a restauracao expressa devolve a vigencia -/
  | restaura (alvo : Nat)
  deriving DecidableEq, Repr

def emVigor (n : Nat) : Bool → List Evento → Bool
  | v, [] => v
  | v, .revoga k :: es => emVigor n (if k == n then false else v) es
  | v, .restaura k :: es => emVigor n (if k == n then true else v) es

/-- `DEL4657:art.2:par.3`. Revogada, a lei nao volta por mais que caiam as leis revogadoras, salvo restauracao
expressa em algum ponto da cadeia. -/
theorem revogada_nao_se_restaura (n : Nat) (es : List Evento) (h : Evento.restaura n ∉ es) :
    emVigor n false es = false := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have h2 : Evento.restaura n ∉ es := fun k => h (List.mem_cons_of_mem _ k)
    cases e with
    | revoga k => simp [emVigor, ih h2]
    | restaura k =>
      have : k ≠ n := fun hk => h (by rw [hk]; exact List.mem_cons_self ..)
      simp [emVigor, this, ih h2]

/-! ### 5. Lacuna: LINDB art. 4 x CTN art. 108 -/

inductive Meio | analogia | costumes | principiosGerais | principiosTributarios | principiosPublico | equidade
  deriving DecidableEq, Repr

/-- O que a parte quer obter com o preenchimento da lacuna. -/
inductive Efeito | exigirTributo | dispensarTributo | outro
  deriving DecidableEq, Repr

/-- `DEL4657:art.4`: ordem do direito comum. -/
def ordemLindb : List Meio := [.analogia, .costumes, .principiosGerais]
/-- `CTN:art.108`: "sucessivamente, na ordem indicada". Costume nao figura. -/
def ordemCtn : List Meio := [.analogia, .principiosTributarios, .principiosPublico, .equidade]

/-- `CF88:art.150:inc.I` e `CTN:art.97:inc.I`: so a lei cria tributo, o que barra todos os meios
(`CTN:art.108:par.1` o repete para a analogia). `CTN:art.108:par.2`: equidade nao dispensa tributo devido. -/
def admite (m : Meio) (e : Efeito) : Bool :=
  match e, m with
  | .exigirTributo, _ => false
  | .dispensarTributo, .equidade => false
  | _, _ => true

/-- Primeiro meio disponivel e admitido, na ordem da norma aplicavel. -/
def integrar (tributaria : Bool) (disponiveis : List Meio) (e : Efeito) : Option Meio :=
  (if tributaria then ordemCtn else ordemLindb).find? fun m =>
    disponiveis.contains m && (!tributaria || admite m e)

/-- Lacuna nunca vira tributo, quaisquer que sejam os argumentos disponiveis. -/
theorem lacuna_nao_cria_tributo (d : List Meio) : integrar true d .exigirTributo = none := by
  simp [integrar, admite]

/-- So com equidade nao se dispensa tributo. -/
theorem equidade_nao_dispensa_tributo (d : List Meio) :
    integrar true d .dispensarTributo ≠ some .equidade := by
  intro h
  have := List.find?_some h
  simp [admite] at this

/-- Com costume e principio disponiveis, a LINDB leva ao costume e o CTN, ao principio de direito tributario:
citar o art. 4 da LINDB em lacuna tributaria muda o fundamento. -/
theorem contraexemplo_lindb_no_lugar_do_ctn :
    integrar false [.costumes, .principiosTributarios, .principiosGerais] .outro = some .costumes ∧
    integrar true [.costumes, .principiosTributarios, .principiosGerais] .outro = some .principiosTributarios := by
  decide

/-! ### 6. Tempo e mudanca de orientacao: LINDB arts. 6, 23 e 24; CTN arts. 105, 106 e 146 -/

/-- `DEL4657:art.6` e `CTN:art.105`: efeito imediato, sem alcancar fato consumado. `CTN:art.106:inc.II:al.c`: em
penalidade, ato nao julgado em definitivo recebe a mais branda. -/
def leiAplicavel (penalidade julgado : Bool) (fato mudanca antiga nova : Nat) : Nat :=
  if mudanca ≤ fato then nova
  else if penalidade && !julgado then min antiga nova
  else antiga

/-- Fato anterior a mudanca nunca sai pior por causa dela. -/
theorem mudanca_nao_agrava_o_passado (pen julg : Bool) (f m antiga nova : Nat) (h : f < m) :
    leiAplicavel pen julg f m antiga nova ≤ antiga := by
  have : ¬ m ≤ f := by omega
  unfold leiAplicavel; rw [if_neg this]; split <;> omega

/-- `DEL4657:art.24` e `CTN:art.146`: orientacao ou criterio juridico novo so alcanca fato posterior. Diferente da
lei, aqui nem a orientacao mais branda retroage por estes dispositivos. -/
def orientacaoAplicavel (fato mudanca antiga nova : Nat) : Nat := if mudanca ≤ fato then nova else antiga

theorem orientacao_nova_so_para_frente (f m antiga nova nova' : Nat) (h : f < m) :
    orientacaoAplicavel f m antiga nova = orientacaoAplicavel f m antiga nova' := by
  have : ¬ m ≤ f := by omega
  simp [orientacaoAplicavel, this]

/-! ### 7. Canones do CTN, arts. 109 a 112, e art. 5 da LINDB -/

inductive Canone | finalidade | literal | favoravelAoAcusado | conceitoDePrivado | reservaLegal
  deriving DecidableEq, Repr

inductive Assunto | incidencia | isencaoOuSuspensao | penalidade | conceitoPrivado | geral
  deriving DecidableEq, Repr

/-- `CTN:art.111` (literal), `CTN:art.112` (duvida favorece o acusado), `CTN:art.109` e `CTN:art.110` (conceito de
direito privado), `CTN:art.97` (reserva legal); no silencio do CTN, `DEL4657:art.5` (fins sociais e bem comum). -/
def canone : Assunto → Canone
  | .incidencia => .reservaLegal
  | .isencaoOuSuspensao => .literal
  | .penalidade => .favoravelAoAcusado
  | .conceitoPrivado => .conceitoDePrivado
  | .geral => .finalidade

/-- `CTN:art.112`: havendo duvida (mais de uma leitura possivel), aplica-se a menos gravosa. -/
def penaNaDuvida (primeira : Nat) (demais : List Nat) : Nat := demais.foldl min primeira

theorem na_duvida_a_menor (p : Nat) (ds : List Nat) :
    penaNaDuvida p ds ≤ p ∧ ∀ d ∈ ds, penaNaDuvida p ds ≤ d := by
  induction ds generalizing p with
  | nil => simp [penaNaDuvida]
  | cons x xs ih =>
    have h := ih (min p x)
    have e : penaNaDuvida p (x :: xs) = penaNaDuvida (min p x) xs := rfl
    rw [e]
    refine ⟨by omega, ?_⟩
    intro d hd
    rcases List.mem_cons.1 hd with k | k
    · omega
    · exact h.2 d k

/-- Sem duvida nao ha favor: leitura unica se aplica como esta. -/
theorem sem_duvida_sem_favor (p : Nat) : penaNaDuvida p [] = p := rfl

end BrTaxChecks.Lindb
