import BrTaxChecks.Lindb

namespace BrTaxChecks.ModeloDecisao

open BrTaxChecks.Lindb (Meio Efeito integrar)

/-!
Modelo de decisao com tres tipos de norma: regras ("se X, entao Y"), principios ("para X, entao Y") e postulados
(como resolver o conflito entre as outras). Explicacao sem Lean em `docs/modelo_decisao.md`.

Caminho unico: fatos -> qualificacao -> regras aplicaveis -> conflito (`Lindb`) -> lacuna (`CTN:art.108`) ->
ponderacao e proporcionalidade -> norma individual. O julgador nao informa o resultado: informa fatos e juizos
abertos, e o resultado e calculado.

Limite: o Lean nao sabe quando o julgador formou convicao nem se declarou fatos e pesos com honestidade. O que se
prova e onde a escolha pode estar, e que fora desses pontos ela nao cabe.
-/

/-! ### 1. Regras: subsuncao -/

/-- Condicao da hipotese: fato provado, ou conceito indeterminado que depende de juizo. -/
inductive Cond | fato (i : Nat) | conceito (k : Nat)
  deriving DecidableEq, Repr

/-- "Se todas as condicoes, entao a consequencia", dentro da faixa `[minimo, maximo]` ("ate 12 anos"). -/
structure Regra where
  id : Nat
  se : List Cond
  minimo : Nat
  maximo : Nat
  deriving DecidableEq, Repr

def satisfaz (fatos juizos : List Bool) : Cond → Bool
  | .fato i => fatos.getD i false
  | .conceito k => juizos.getD k false

/-- Tudo ou nada. -/
def incide (fatos juizos : List Bool) (r : Regra) : Bool := r.se.all (satisfaz fatos juizos)

/-- As regras aplicaveis saem da base inteira, nao de uma lista escolhida pelo julgador. -/
def aplicaveis (base : List Regra) (fatos juizos : List Bool) : List Regra := base.filter (incide fatos juizos)

theorem nenhuma_aplicavel_omitida (base : List Regra) (f j : List Bool) (r : Regra) :
    r ∈ aplicaveis base f j ↔ r ∈ base ∧ incide f j r = true := by simp [aplicaveis]

/-- Uma condicao que falha basta para a regra nao incidir. -/
theorem tudo_ou_nada (f j : List Bool) (r : Regra) (c : Cond) (hc : c ∈ r.se) (h : satisfaz f j c = false) :
    incide f j r = false := by
  cases k : incide f j r with
  | false => rfl
  | true => rw [incide, List.all_eq_true] at k; rw [k c hc] at h; cases h

/-! ### 2. Principios e postulados: ponderacao e proporcionalidade

Intensidades ordinais: 0 nada, 1 leve, 2 media, 3 total. Nao ha medida mais fina que se possa declarar com
honestidade. A ancora positiva e `DEL4657:art.20:par.unico` (necessidade, adequacao e alternativas),
`DEC9830:art.3:par.3` (adequacao, proporcionalidade e razoabilidade) e, para penalidades tributarias,
`CTN:art.113-A`. -/

/-- "Para X, entao Y": a medida realiza o principio `fim` a custa do principio `sacrificado`. -/
structure Medida where
  regra : Nat
  fim : Nat
  fomento : Nat
  sacrificado : Nat
  restricao : Nat
  deriving DecidableEq, Repr

def adequada (m : Medida) : Bool := decide (0 < m.fomento)

/-- Nenhuma alternativa para o mesmo fim e tao eficaz com menor restricao. -/
def necessaria (alts : List Medida) (m : Medida) : Bool :=
  alts.all fun m' => !(m'.fim == m.fim && decide (m.fomento ≤ m'.fomento) && decide (m'.restricao < m.restricao))

/-- Ganho superior ao custo. No empate a restricao nao se justifica. `peso p`: peso do principio `p`. -/
def estrita (peso : Nat → Nat) (m : Medida) : Bool :=
  decide (peso m.sacrificado * m.restricao < peso m.fim * m.fomento)

/-- O principio que cede conserva um minimo: nao ha restricao total. -/
def preservaNucleo (m : Medida) : Bool := decide (m.restricao < 3)

def proporcional (peso : Nat → Nat) (alts : List Medida) (m : Medida) : Bool :=
  adequada m && necessaria alts m && estrita peso m && preservaNucleo m

/-- Colisao entre principios nao e colisao entre regras: o vencedor avanca e o vencido nao chega a zero. -/
theorem ambos_principios_sobrevivem (peso : Nat → Nat) (alts : List Medida) (m : Medida)
    (h : proporcional peso alts m = true) : 0 < m.fomento ∧ 0 < 3 - m.restricao := by
  simp only [proporcional, adequada, preservaNucleo, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

/-- O exame de necessidade nunca elimina todas as opcoes: se ha medida adequada, alguma e adequada e necessaria. -/
theorem sempre_ha_medida_necessaria (alts : List Medida) (m : Medida) (hm : m ∈ alts) (ha : adequada m = true) :
    ∃ n ∈ alts, adequada n = true ∧ n.fim = m.fim ∧ necessaria alts n = true := by
  -- inducao sobre a restricao: se `m` nao e necessaria, ha outra adequada com restricao menor
  generalize hk : m.restricao = k
  induction k using Nat.strongRecOn generalizing m with
  | ind k ih =>
    cases hn : necessaria alts m with
    | true => exact ⟨m, hm, ha, rfl, hn⟩
    | false =>
      rw [necessaria, List.all_eq_false] at hn
      obtain ⟨m', hm', h⟩ := hn
      simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨hf, hg⟩, hr⟩ := h
      have ha' : adequada m' = true := by simp only [adequada, decide_eq_true_eq] at ha ⊢; omega
      obtain ⟨n, h1, h2, h3, h4⟩ := ih m'.restricao (by omega) m' hm' ha' rfl
      exact ⟨n, h1, h2, by rw [h3, hf], h4⟩

/-- Rejeitar por desnecessaria independe de pesos: e a parte do exame em que a preferencia nao entra. -/
theorem desnecessaria_cai_com_qualquer_peso (peso : Nat → Nat) (alts : List Medida) (m : Medida)
    (h : necessaria alts m = false) : proporcional peso alts m = false := by simp [proporcional, h]

/-! ### 3. O problema: peso livre justifica qualquer resultado -/

/-- Se a medida traz algum ganho e algum custo, ha pesos (todos positivos) que a aprovam e pesos que a reprovam. Quem fixa os pesos
depois de conhecer o caso pode justificar os dois lados: a proporcionalidade em sentido estrito, sozinha, nao impede
a inversao. -/
theorem peso_livre_justifica_tudo (m : Medida) (hf : 0 < m.fomento) (hr : 0 < m.restricao)
    (hd : m.fim ≠ m.sacrificado) :
    (∃ peso : Nat → Nat, (∀ p, 0 < peso p) ∧ estrita peso m = true) ∧
    (∃ peso : Nat → Nat, (∀ p, 0 < peso p) ∧ estrita peso m = false) := by
  refine ⟨⟨fun p => if p = m.fim then m.restricao + 1 else 1, ?_, ?_⟩,
    ⟨fun p => if p = m.fim then 1 else m.fomento, ?_, ?_⟩⟩
  · intro p; dsimp only; split <;> omega
  · have : m.restricao + 1 ≤ (m.restricao + 1) * m.fomento := Nat.le_mul_of_pos_right _ hf
    simp only [estrita, Ne.symm hd, if_true, if_false, decide_eq_true_eq]; omega
  · intro p; dsimp only; split <;> omega
  · have : m.fomento ≤ m.fomento * m.restricao := Nat.le_mul_of_pos_right _ hr
    simp only [estrita, Ne.symm hd, if_true, if_false, decide_eq_false_iff_not]; omega

/-- O remedio: pesos comuns aos casos. Dois casos opoem os mesmos principios; no primeiro a medida foi aprovada, no
segundo (com alguma restricao) foi reprovada. Existe um par de pesos que justifique as duas decisoes se, e somente
se, a relacao ganho/custo do primeiro for maior que a do segundo. Fora disso as decisoes sao incoerentes, qualquer
que seja o discurso que as acompanhe. -/
theorem coerencia_entre_casos (f1 r1 f2 r2 : Nat) (h2 : 0 < r2) :
    (∃ pf pr : Nat, pr * r1 < pf * f1 ∧ ¬ pr * r2 < pf * f2) ↔ f2 * r1 < f1 * r2 := by
  constructor
  · rintro ⟨pf, pr, a, b⟩
    have b : pf * f2 ≤ pr * r2 := Nat.le_of_not_lt b
    apply Nat.lt_of_not_le
    intro c
    have x1 : pr * r1 * r2 < pf * f1 * r2 := Nat.mul_lt_mul_of_pos_right a h2
    have x2 : pf * (f1 * r2) ≤ pf * (f2 * r1) := Nat.mul_le_mul_left pf c
    have x3 : pf * f2 * r1 ≤ pr * r2 * r1 := Nat.mul_le_mul_right r1 b
    have e1 : pf * f1 * r2 = pf * (f1 * r2) := Nat.mul_assoc ..
    have e2 : pf * f2 * r1 = pf * (f2 * r1) := Nat.mul_assoc ..
    have e3 : pr * r2 * r1 = pr * r1 * r2 := Nat.mul_right_comm ..
    omega
  · intro h
    refine ⟨r2, f2, ?_, ?_⟩
    · rw [Nat.mul_comm r2 f1]; exact h
    · rw [Nat.mul_comm r2 f2]; exact Nat.lt_irrefl _

/-! ### 4. O caminho da decisao -/

/-- O que o caso traz de fora: base de regras, fatos provados, relacoes entre regras (calculadas por `Lindb`, e que
podem depender de juizo aberto) e as medidas em ponderacao. -/
structure Caso where
  base : List Regra
  fatos : List Bool
  /-- quantos conceitos indeterminados ou leituras em aberto ha -/
  abertos : Nat
  /-- quantos principios entram na ponderacao -/
  principios : Nat
  conflita : List Bool → Nat → Nat → Bool
  vence : List Bool → Nat → Nat → Bool
  medidas : List Medida
  meios : List Meio
  efeito : Efeito
  /-- lacuna tributaria segue `CTN:art.108`; as demais, `DEL4657:art.4` -/
  tributaria : Bool := true

/-- Tudo o que o julgador escolhe: conceitos e leituras (sim ou nao) e pesos. -/
structure Juizos where
  conceitos : List Bool
  pesos : List Nat
  deriving DecidableEq, Repr

inductive Saida
  /-- regras que incidem e nao cedem a outra -/
  | aplica (regras : List Nat)
  /-- antinomia real resolvida pela proporcionalidade -/
  | pondera (regra : Nat)
  /-- lacuna preenchida -/
  | integra (m : Meio)
  /-- `CF88:art.5:inc.II`: sem regra nem integracao possivel, nao ha dever -/
  | semDever
  /-- as premissas declaradas nao bastam; faltam razoes, nao se inventa resultado -/
  | naoDecide
  deriving DecidableEq, Repr

/-- Regras que nao cedem: vencem toda regra aplicavel com que conflitam. -/
def firmes (c : Caso) (j : Juizos) (ap : List Regra) : List Regra :=
  ap.filter fun r => ap.all fun s => !c.conflita j.conceitos r.id s.id || c.vence j.conceitos r.id s.id

/-- O conflito esta resolvido se toda regra afastada perdeu para alguma firme. -/
def resolvido (c : Caso) (j : Juizos) (ap : List Regra) : Bool :=
  ap.all fun r => (firmes c j ap).contains r ||
    (firmes c j ap).any fun s => c.conflita j.conceitos s.id r.id && c.vence j.conceitos s.id r.id

def decidir (c : Caso) (j : Juizos) : Saida :=
  let ap := aplicaveis c.base c.fatos j.conceitos
  if ap.isEmpty then
    match integrar c.tributaria c.meios c.efeito with
    | some m => .integra m
    | none => .semDever
  else if resolvido c j ap then .aplica ((firmes c j ap).map (·.id))
  else
    match c.medidas.filter fun m =>
        (ap.any fun r => r.id == m.regra) && proporcional (fun p => j.pesos.getD p 0) c.medidas m with
    | [m] => .pondera m.regra
    | _ => .naoDecide

/-- Principio nao afasta regra: resolvido o conflito, pesos e medidas sao irrelevantes. -/
theorem principio_nao_afasta_regra (c : Caso) (j : Juizos) (pesos : List Nat) (ms : List Medida)
    (h1 : aplicaveis c.base c.fatos j.conceitos ≠ [])
    (h2 : resolvido c j (aplicaveis c.base c.fatos j.conceitos) = true) :
    decidir { c with medidas := ms } { j with pesos := pesos } = decidir c j := by
  have e : (aplicaveis c.base c.fatos j.conceitos).isEmpty = false := by
    cases k : aplicaveis c.base c.fatos j.conceitos with
    | nil => exact absurd k h1
    | cons => rfl
  have h2' : resolvido { c with medidas := ms } { j with pesos := pesos }
      (aplicaveis c.base c.fatos j.conceitos) = true := h2
  unfold decidir
  simp only [e, h2, h2']
  rfl

/-- Sem regra aplicavel, tributo nao se exige, quaisquer que sejam os argumentos, conceitos e pesos. -/
theorem sem_regra_nao_ha_tributo (c : Caso) (j : Juizos)
    (h : aplicaveis c.base c.fatos j.conceitos = []) (he : c.efeito = .exigirTributo)
    (ht : c.tributaria = true) : decidir c j = .semDever := by
  unfold decidir
  simp [h, he, ht, Lindb.lacuna_nao_cria_tributo]

/-- Regra firme e regra que incide: o caminho nunca aplica norma cuja hipotese nao ocorreu. -/
theorem so_aplica_o_que_incide (c : Caso) (j : Juizos) (rs : List Nat) (i : Nat)
    (h : decidir c j = .aplica rs) (hi : i ∈ rs) :
    ∃ r ∈ c.base, r.id = i ∧ incide c.fatos j.conceitos r = true := by
  unfold decidir at h
  dsimp only at h
  split at h
  · split at h <;> cases h
  · split at h
    · injection h with h
      subst h
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hi
      have := (List.mem_filter.1 hr).1
      exact ⟨r, ((nenhuma_aplicavel_omitida ..).1 this).1, rfl, ((nenhuma_aplicavel_omitida ..).1 this).2⟩
    · split at h <;> cases h

/-! ### 5. Margem de escolha: onde a preferencia do julgador ainda cabe -/

def todosBool : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (todosBool n).flatMap fun l => [false :: l, true :: l]

/-- Pesos em tres graus: leve, medio, grave. -/
def todosPesos : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => (todosPesos n).flatMap fun l => [1 :: l, 2 :: l, 3 :: l]

def todosJuizos (c : Caso) : List Juizos :=
  (todosBool c.abertos).flatMap fun b => (todosPesos c.principios).map fun p => ⟨b, p⟩

/-- Juizo que responde a tudo o que esta em aberto, e so a isso. -/
def valido (c : Caso) (j : Juizos) : Prop :=
  j.conceitos.length = c.abertos ∧ j.pesos.length = c.principios ∧ ∀ p ∈ j.pesos, 1 ≤ p ∧ p ≤ 3

instance (c : Caso) (j : Juizos) : Decidable (valido c j) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ ∀ p ∈ j.pesos, _))

theorem todosBool_completo (l : List Bool) : l ∈ todosBool l.length := by
  induction l with
  | nil => simp [todosBool]
  | cons b l ih =>
    simp only [List.length_cons, todosBool, List.mem_flatMap]
    exact ⟨l, ih, by cases b <;> simp⟩

theorem todosPesos_completo (l : List Nat) (h : ∀ p ∈ l, 1 ≤ p ∧ p ≤ 3) : l ∈ todosPesos l.length := by
  induction l with
  | nil => simp [todosPesos]
  | cons p l ih =>
    simp only [List.length_cons, todosPesos, List.mem_flatMap]
    refine ⟨l, ih fun q hq => h q (List.mem_cons_of_mem _ hq), ?_⟩
    have := h p (List.mem_cons_self ..)
    have : p = 1 ∨ p = 2 ∨ p = 3 := by omega
    rcases this with rfl | rfl | rfl <;> simp

theorem todosJuizos_completo (c : Caso) (j : Juizos) (h : valido c j) : j ∈ todosJuizos c := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [todosJuizos, List.mem_flatMap, List.mem_map]
  exact ⟨j.conceitos, h1 ▸ todosBool_completo _, j.pesos, h2 ▸ todosPesos_completo _ h3, rfl⟩

/-- Todos os resultados que algum julgador poderia alcancar sem sair do modelo. -/
def margem (c : Caso) : List Saida := ((todosJuizos c).map (decidir c)).eraseDups

/-- Fora da margem nao ha decisao valida: nenhum discurso leva ate la. -/
theorem fora_da_margem_e_inalcancavel (c : Caso) (s : Saida) (h : ∀ j ∈ todosJuizos c, decidir c j ≠ s)
    (j : Juizos) (hj : valido c j) : decidir c j ≠ s := h j (todosJuizos_completo c j hj)

/-- Vinculacao: se todos os juizos listados dao o mesmo resultado, a preferencia e irrelevante. Dois julgadores
quaisquer, com qualquer inclinacao, chegam ao mesmo lugar. -/
def vinculada (c : Caso) (s : Saida) : Bool := (todosJuizos c).all fun j => decide (decidir c j = s)

theorem vinculada_dispensa_preferencia (c : Caso) (s : Saida) (h : vinculada c s = true) (j : Juizos)
    (hj : valido c j) : decidir c j = s := by
  rw [vinculada, List.all_eq_true] at h
  exact of_decide_eq_true (h j (todosJuizos_completo c j hj))

/-- Inverte a resposta ao juizo `k`. -/
def inverte : Nat → List Bool → List Bool
  | _, [] => []
  | 0, b :: l => (!b) :: l
  | k + 1, b :: l => b :: inverte k l

/-- Se inverter cada juizo aberto, isoladamente e em qualquer contexto, nunca muda o resultado, entao mudar todos ao
mesmo tempo tambem nao muda. Consequencia: resultado que varia tem sempre ao menos um juizo decisivo identificavel, e
e ele que precisa de motivacao. -/
theorem variacao_tem_juizo_decisivo {α : Type} (n : Nat) (f : List Bool → α)
    (h : ∀ l k, l.length = n → k < n → f (inverte k l) = f l) (l l' : List Bool)
    (hl : l.length = n) (hl' : l'.length = n) : f l = f l' := by
  induction n generalizing f l l' with
  | zero => rw [List.length_eq_zero.1 hl, List.length_eq_zero.1 hl']
  | succ n ih =>
    cases l with
    | nil => simp at hl
    | cons b t => cases l' with
      | nil => simp at hl'
      | cons b' t' =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hl hl'
        have passo : f (b :: t) = f (b :: t') :=
          ih (fun m => f (b :: m)) (fun m k hm hk => h (b :: m) (k + 1) (by simp [hm]) (by omega)) t t' hl hl'
        rw [passo]
        by_cases e : b = b'
        · rw [e]
        · have h0 := h (b :: t') 0 (by simp [hl']) (by omega)
          have : (!b) = b' := by cases b <;> cases b' <;> simp_all
          simp only [inverte, this] at h0
          exact h0.symm

/-- O conceito `k` muda o resultado em ao menos um contexto. -/
def conceitoDecide (c : Caso) (k : Nat) : Bool :=
  (todosJuizos c).any fun j => decide (decidir c { j with conceitos := inverte k j.conceitos } ≠ decidir c j)

/-- Trocar os pesos muda o resultado em ao menos um contexto. -/
def pesosDecidem (c : Caso) : Bool :=
  (todosJuizos c).any fun j => (todosPesos c.principios).any fun p =>
    decide (decidir c { j with pesos := p } ≠ decidir c j)

/-- O que precisa ser motivado: os conceitos decisivos e, com o numero `c.abertos`, os pesos, se decidirem. -/
def decisivos (c : Caso) : List Nat :=
  (List.range c.abertos).filter (conceitoDecide c) ++ (if pesosDecidem c then [c.abertos] else [])

/-- Sem ponto decisivo, todos os julgadores chegam ao mesmo resultado. Pela contrapositiva: se dois julgadores podem
divergir, `decisivos` aponta onde, e a auditoria cobra a motivacao desse ponto. -/
theorem sem_ponto_decisivo_ha_vinculacao (c : Caso) (h : decisivos c = []) (j j' : Juizos)
    (hj : valido c j) (hj' : valido c j') : decidir c j = decidir c j' := by
  obtain ⟨h1, h2⟩ := List.append_eq_nil.1 h
  have hp : pesosDecidem c = false := by cases k : pesosDecidem c <;> simp_all
  -- pesos
  have passo : decidir c { j with pesos := j'.pesos } = decidir c j := by
    rw [pesosDecidem, List.any_eq_false] at hp
    have a := hp j (todosJuizos_completo c j hj)
    rw [Bool.not_eq_true, List.any_eq_false] at a
    have b := a j'.pesos (hj'.2.1 ▸ todosPesos_completo _ hj'.2.2)
    simpa using b
  rw [← passo]
  -- conceitos
  have q := variacao_tem_juizo_decisivo c.abertos (fun l => decidir c ⟨l, j'.pesos⟩) (by
    intro l k hl hk
    have hc : conceitoDecide c k = false := by
      cases e : conceitoDecide c k with
      | false => rfl
      | true =>
        have : k ∈ (List.range c.abertos).filter (conceitoDecide c) := List.mem_filter.2 ⟨List.mem_range.2 hk, e⟩
        rw [h1] at this; cases this
    rw [conceitoDecide, List.any_eq_false] at hc
    have := hc ⟨l, j'.pesos⟩ (todosJuizos_completo c _ ⟨hl, hj'.2.1, hj'.2.2⟩)
    simpa using this) j.conceitos j'.conceitos hj.1 hj'.1
  exact q

/-! ### 6. Auditoria de uma decisao pronta -/

/-- O que se le numa decisao: juizos assumidos, regras examinadas, alternativas e consequencias consideradas,
pontos motivados, resultado e, se houver, a medida concreta (pena, multa) dentro da faixa da regra. -/
structure Decisao where
  juizos : Juizos
  examinadas : List Nat
  alternativas : List Nat
  consequencias : List Nat
  motivados : List Nat
  resultado : Saida
  dosagem : Option (Nat × Nat) := none

inductive Defeito
  | juizoIncompleto | regraOmitida | alternativaOmitida | consequenciaOmitida | juizoSemMotivo | foraDaFaixa | dosagemSemMotivo
  | resultadoNaoDecorre
  deriving DecidableEq, Repr

def temRegraOmitida (c : Caso) (d : Decisao) : Bool :=
  !((aplicaveis c.base c.fatos d.juizos.conceitos).all fun r => d.examinadas.contains r.id)

/-- `DEL4657:art.20:par.unico`: a motivacao enfrenta as "possiveis alternativas". So na ponderacao. -/
def ponderou : Saida → Bool | .pondera _ => true | .naoDecide => true | _ => false

def temAlternativaOmitida (c : Caso) (d : Decisao) : Bool :=
  ponderou d.resultado && !(c.medidas.all fun m => d.alternativas.contains m.regra)

/-- `DEL4657:art.20`: consequencias praticas de cada alternativa, nao so da escolhida. -/
def temConsequenciaOmitida (c : Caso) (d : Decisao) : Bool :=
  ponderou d.resultado && !(c.medidas.all fun m => d.consequencias.contains m.regra)

/-- `DEC9830:art.2:par.2`: a motivacao indica a interpretacao adotada. Exigida nos juizos decisivos. -/
def temJuizoSemMotivo (c : Caso) (d : Decisao) : Bool := !((decisivos c).all fun k => d.motivados.contains k)

/-- A regra `i` fundamenta o resultado. -/
def aplicou : Saida → Nat → Bool
  | .aplica rs, i => rs.contains i
  | .pondera r, i => r == i
  | _, _ => false

/-- A medida concreta tem de caber na faixa de regra que o resultado aplicou. -/
def dosagemFora (c : Caso) (d : Decisao) : Bool :=
  match d.dosagem with
  | none => false
  | some (i, v) => !(aplicou d.resultado i && c.base.any fun r => r.id == i && decide (r.minimo ≤ v) && decide (v ≤ r.maximo))

/-- Dentro da faixa a escolha continua aberta (de 0 a 12 anos). O motivo dela leva o numero `c.abertos + 1`.
`dosagem = none` quer dizer que a medida ainda nao foi individualizada. -/
def dosagemSemMotivo (c : Caso) (d : Decisao) : Bool :=
  match d.dosagem with
  | none => false
  | some (i, _) => (c.base.any fun r => r.id == i && decide (r.minimo < r.maximo)) && !d.motivados.contains (c.abertos + 1)

def resultadoNaoDecorre (c : Caso) (d : Decisao) : Bool := decide (decidir c d.juizos ≠ d.resultado)

def auditar (c : Caso) (d : Decisao) : List Defeito :=
  (if !decide (valido c d.juizos) then [.juizoIncompleto] else []) ++
  (if temRegraOmitida c d then [.regraOmitida] else []) ++
  (if temAlternativaOmitida c d then [.alternativaOmitida] else []) ++
  (if temConsequenciaOmitida c d then [.consequenciaOmitida] else []) ++
  (if temJuizoSemMotivo c d then [.juizoSemMotivo] else []) ++
  (if dosagemFora c d then [.foraDaFaixa] else []) ++
  (if dosagemSemMotivo c d then [.dosagemSemMotivo] else []) ++
  (if resultadoNaoDecorre c d then [.resultadoNaoDecorre] else [])

/-- Conformidade dita sem o auditor: o que a decisao tem de cumprir. -/
structure Conforme (c : Caso) (d : Decisao) : Prop where
  completo : valido c d.juizos
  examinou : ∀ r ∈ c.base, incide c.fatos d.juizos.conceitos r = true → r.id ∈ d.examinadas
  alternativas : ponderou d.resultado = true → ∀ m ∈ c.medidas, m.regra ∈ d.alternativas
  consequencias : ponderou d.resultado = true → ∀ m ∈ c.medidas, m.regra ∈ d.consequencias
  motivou : ∀ k ∈ decisivos c, k ∈ d.motivados
  faixa : ∀ i v, d.dosagem = some (i, v) → aplicou d.resultado i = true ∧ ∃ r ∈ c.base, r.id = i ∧ r.minimo ≤ v ∧ v ≤ r.maximo
  dosou : ∀ i v, d.dosagem = some (i, v) → (∃ r ∈ c.base, r.id = i ∧ r.minimo < r.maximo) → c.abertos + 1 ∈ d.motivados
  decorre : decidir c d.juizos = d.resultado

/-- A auditoria sai limpa se, e somente se, a decisao cumpre todos os requisitos. -/
theorem auditoria_limpa_sse_conforme (c : Caso) (d : Decisao) : auditar c d = [] ↔ Conforme c d := by
  have ite_nil : ∀ (b : Bool) (x : Defeito), (if b then [x] else []) = ([] : List Defeito) ↔ b = false := by
    intro b x; cases b <;> simp
  simp only [auditar, List.append_eq_nil, ite_nil]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h7⟩, h6⟩
    refine ⟨by simpa using h0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r hr hi
      simp only [temRegraOmitida, Bool.not_eq_false', List.all_eq_true] at h1
      simpa using h1 r ((nenhuma_aplicavel_omitida ..).2 ⟨hr, hi⟩)
    · intro p m hm
      simp only [temAlternativaOmitida, p, Bool.true_and, Bool.not_eq_false', List.all_eq_true] at h2
      simpa using h2 m hm
    · intro p m hm
      simp only [temConsequenciaOmitida, p, Bool.true_and, Bool.not_eq_false', List.all_eq_true] at h3
      simpa using h3 m hm
    · intro k hk
      simp only [temJuizoSemMotivo, Bool.not_eq_false', List.all_eq_true] at h4
      simpa using h4 k hk
    · intro i v e
      simp only [dosagemFora, e, Bool.not_eq_false', List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq] at h5
      obtain ⟨k, r, hr, ⟨a, b⟩, c⟩ := h5
      exact ⟨k, r, hr, a, b, c⟩
    · rintro i v e ⟨r, hr, a, b⟩
      have x : (c.base.any fun r => r.id == i && decide (r.minimo < r.maximo)) = true :=
        List.any_eq_true.2 ⟨r, hr, by simp [a, b]⟩
      simp only [dosagemSemMotivo, e, x, Bool.true_and, Bool.not_eq_false'] at h7
      simpa using h7
    · simpa [resultadoNaoDecorre] using h6
  · intro h
    refine ⟨⟨⟨⟨⟨⟨⟨by simpa using h.completo, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · simp only [temRegraOmitida, Bool.not_eq_false', List.all_eq_true]
      intro r hr
      have := (nenhuma_aplicavel_omitida ..).1 hr
      simpa using h.examinou r this.1 this.2
    · cases p : ponderou d.resultado with
      | false => simp [temAlternativaOmitida, p]
      | true =>
        simp only [temAlternativaOmitida, p, Bool.true_and, Bool.not_eq_false', List.all_eq_true]
        intro m hm; simpa using h.alternativas p m hm
    · cases p : ponderou d.resultado with
      | false => simp [temConsequenciaOmitida, p]
      | true =>
        simp only [temConsequenciaOmitida, p, Bool.true_and, Bool.not_eq_false', List.all_eq_true]
        intro m hm; simpa using h.consequencias p m hm
    · simp only [temJuizoSemMotivo, Bool.not_eq_false', List.all_eq_true]
      intro k hk; simpa using h.motivou k hk
    · cases e : d.dosagem with
      | none => simp [dosagemFora, e]
      | some x =>
        obtain ⟨k, r, hr, a, b, c'⟩ := h.faixa x.1 x.2 (by rw [e])
        simp only [dosagemFora, e, Bool.not_eq_false', List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
          decide_eq_true_eq]
        exact ⟨k, r, hr, ⟨a, b⟩, c'⟩
    · cases e : d.dosagem with
      | none => simp [dosagemSemMotivo, e]
      | some x =>
        cases y : c.base.any fun r => r.id == x.1 && decide (r.minimo < r.maximo) with
        | false => simp only [dosagemSemMotivo, e, y, Bool.false_and]
        | true =>
          simp only [dosagemSemMotivo, e, y, Bool.true_and, Bool.not_eq_false']
          obtain ⟨r, hr, z⟩ := List.any_eq_true.1 y
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at z
          simpa using h.dosou x.1 x.2 (by rw [e]) ⟨r, hr, z.1, z.2⟩
    · simpa [resultadoNaoDecorre] using h.decorre

/-- Divergencia localizada: duas decisoes conformes sobre o mesmo caso, com resultados diferentes, divergem em algum
juizo declarado. Nao ha divergencia sem premissa que a explique. -/
theorem divergencia_tem_premissa (c : Caso) (d d' : Decisao) (h : auditar c d = []) (h' : auditar c d' = [])
    (hr : d.resultado ≠ d'.resultado) : d.juizos ≠ d'.juizos := by
  intro e
  have a := ((auditoria_limpa_sse_conforme c d).1 h).decorre
  have b := ((auditoria_limpa_sse_conforme c d').1 h').decorre
  rw [e] at a
  exact hr (a.symm.trans b)

/-- O teorema anterior trata do resultado, nao da medida concreta. Para esta: se duas decisoes conformes aplicam a
mesma regra com medidas diferentes, as duas tiveram de motivar a dosagem. `hu`: cada regra tem numero proprio. -/
theorem doses_diferentes_exigem_motivo (c : Caso) (d d' : Decisao) (i v v' : Nat)
    (hu : ∀ r ∈ c.base, ∀ s ∈ c.base, r.id = s.id → r = s)
    (h : auditar c d = []) (h' : auditar c d' = [])
    (e : d.dosagem = some (i, v)) (e' : d'.dosagem = some (i, v')) (hv : v ≠ v') :
    c.abertos + 1 ∈ d.motivados ∧ c.abertos + 1 ∈ d'.motivados := by
  have k := (auditoria_limpa_sse_conforme c d).1 h
  have k' := (auditoria_limpa_sse_conforme c d').1 h'
  obtain ⟨_, r, hr, a, b1, b2⟩ := k.faixa i v e
  obtain ⟨_, s, hs, a', b1', b2'⟩ := k'.faixa i v' e'
  have := hu r hr s hs (a.trans a'.symm)
  subst this
  have x : ∃ r ∈ c.base, r.id = i ∧ r.minimo < r.maximo := ⟨r, hr, a, by omega⟩
  exact ⟨k.dosou i v e x, k'.dosou i v' e' x⟩

/-- Conclusao fixada antes e fora da margem e sempre acusada, quaisquer que sejam as premissas apresentadas. -/
theorem conclusao_previa_fora_da_margem_e_acusada (c : Caso) (d : Decisao)
    (h : ∀ j ∈ todosJuizos c, decidir c j ≠ d.resultado) : auditar c d ≠ [] := by
  intro e
  have k := (auditoria_limpa_sse_conforme c d).1 e
  exact h _ (todosJuizos_completo c _ k.completo) k.decorre

/-- O limite do modelo: todo resultado dentro da margem admite decisao com auditoria limpa. Quem escolhe o resultado
antes e procura as premissas depois passa, se o resultado couber na margem e os pontos decisivos forem motivados. A
garantia esta em estreitar a margem e expor esses pontos, nao em ler a intencao. -/
theorem dentro_da_margem_sempre_ha_justificativa (c : Caso) (j : Juizos) (hj : valido c j) :
    ∃ d : Decisao, d.resultado = decidir c j ∧ auditar c d = [] := by
  refine ⟨⟨j, c.base.map (·.id), c.medidas.map (·.regra), c.medidas.map (·.regra), decisivos c, decidir c j, none⟩,
    rfl, (auditoria_limpa_sse_conforme ..).2 ⟨hj, ?_, ?_, ?_, fun _ h => h, ?_, ?_, rfl⟩⟩
  · intro r hr _; exact List.mem_map_of_mem (·.id) hr
  · intro _ m hm; exact List.mem_map_of_mem (·.regra) hm
  · intro _ m hm; exact List.mem_map_of_mem (·.regra) hm
  · intro i v e; cases e
  · intro i v e; cases e

/-! ### 7. Exemplos -/

/-- "Se matar, entao prisao por ate 12 anos" (regra 1), com a excludente da legitima defesa (regra 2), que depende de
um conceito aberto: a reacao foi moderada? Exemplo didatico; o Codigo Penal nao esta no registro. Fatos: 0 matou,
1 reagiu a agressao injusta. -/
def homicidio (reagiu : Bool) : Caso where
  base := [⟨1, [.fato 0], 0, 12⟩, ⟨2, [.fato 0, .fato 1, .conceito 0], 0, 0⟩]
  fatos := [true, reagiu]
  abertos := 1
  principios := 0
  conflita := fun _ a b => a != b
  vence := fun _ a b => a == 2 && b == 1
  medidas := []
  meios := []
  efeito := .outro
  tributaria := false

/-- Sem agressao previa nao ha margem: condena-se, e o conceito aberto e irrelevante. -/
theorem homicidio_simples_vincula :
    margem (homicidio false) = [.aplica [1]] ∧ decisivos (homicidio false) = [] := by decide

/-- Com agressao previa ha dois resultados, e a auditoria sabe qual ponto precisa de motivo. -/
theorem homicidio_com_agressao_abre_margem :
    margem (homicidio true) = [.aplica [1], .aplica [2]] ∧ decisivos (homicidio true) = [0] := by decide

/-- Pena de 10 anos com motivo (ponto 2, a dosagem) passa; sem motivo, nao; de 13, nao; absolver sem dizer por que a reacao foi moderada, tambem nao. -/
theorem auditoria_do_homicidio :
    auditar (homicidio false) ⟨⟨[false], []⟩, [1], [], [], [2], .aplica [1], some (1, 10)⟩ = [] ∧
    auditar (homicidio false) ⟨⟨[false], []⟩, [1], [], [], [], .aplica [1], some (1, 10)⟩ = [.dosagemSemMotivo] ∧
    auditar (homicidio false) ⟨⟨[false], []⟩, [1], [], [], [2], .aplica [1], some (1, 13)⟩ = [.foraDaFaixa] ∧
    auditar (homicidio true) ⟨⟨[true], []⟩, [1, 2], [], [], [], .aplica [2], none⟩ = [.juizoSemMotivo] := by decide

/-- Decisao retorica: escolhe absolver quem nao sofreu agressao e invoca a excludente. A conclusao nao decorre. -/
theorem absolvicao_sem_fato_e_acusada :
    auditar (homicidio false) ⟨⟨[true], []⟩, [1, 2], [], [], [0], .aplica [2], none⟩ = [.resultadoNaoDecorre] := by
  decide

/-- Conflito entre duas regras tributarias levado ao modelo. Pontos em aberto: 0, a lei complementar e sempre
superior a ordinaria?; 1, a especialidade vem antes da hierarquia de competencia?; 2, a materia e reservada a lei
complementar? (`par` recebe a resposta). O vencedor vem de `Lindb.resolver`. -/
def casoDePar (par : Bool → Lindb.Par) (t : Nat) : Caso where
  base := [⟨1, [.fato 0], 0, 0⟩, ⟨2, [.fato 0], 0, 0⟩]
  fatos := [true]
  abertos := 3
  principios := 0
  conflita := fun j a b => a != b && Lindb.resolver ⟨j.getD 0 false, j.getD 1 false⟩ t (par (j.getD 2 false)) != .convivem
  vence := fun j a b =>
    match Lindb.resolver ⟨j.getD 0 false, j.getD 1 false⟩ t (par (j.getD 2 false)) with
    | .prevalece .a _ => a == 1 && b == 2
    | .prevalece .b _ => a == 2 && b == 1
    | _ => false
  medidas := []
  meios := []
  efeito := .outro

/-- Antinomia real hipotetica: a regra 1 manda exibir todos os documentos (principio 0, fiscalizar) e a regra 2 os
protege (principio 1, sigilo). Mesmo grau, mesma data, nenhuma especial. Decide a proporcionalidade. -/
def sigilo (fomento1 restricao1 : Nat) : Caso where
  base := [⟨1, [.fato 0], 0, 0⟩, ⟨2, [.fato 0], 0, 0⟩]
  fatos := [true]
  abertos := 0
  principios := 2
  conflita := fun _ a b => a != b
  vence := fun _ _ _ => false
  medidas := [⟨1, 0, fomento1, 1, restricao1⟩, ⟨2, 1, 2, 0, 1⟩]
  meios := []
  efeito := .outro

/-- Com intensidades proximas os pesos decidem, e a auditoria exige motiva-los. Se a exibicao anula o sigilo
(restricao total), cai para qualquer peso: nunca prevalece. -/
theorem ponderacao_com_e_sem_margem :
    margem (sigilo 2 1) = [.naoDecide, .pondera 1, .pondera 2] ∧ decisivos (sigilo 2 1) = [0] ∧
    (∀ j ∈ todosJuizos (sigilo 3 3), decidir (sigilo 3 3) j ≠ .pondera 1) := by decide

end BrTaxChecks.ModeloDecisao
