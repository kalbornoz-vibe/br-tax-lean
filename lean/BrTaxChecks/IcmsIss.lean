namespace BrTaxChecks.IcmsIss

/-!
ICMS e ISS na transição 2029–2032: normas gerais federais cruzadas com o ADCT.

Dispositivos (texto em `data/ast_json/icms_iss/` e `data/ast_json/nodes/`):
* `ADCT:art.128` — de 2029 a 2032 as alíquotas de ICMS e ISS "serão fixadas nas seguintes proporções
  das alíquotas fixadas nas respectivas legislações": 9/10, 8/10, 7/10, 6/10; § 1º benefícios não
  alcançados pelo caput reduzidos na mesma proporção; § 3º mantidos os percentuais de benefícios já
  reduzidos por força da redução das alíquotas;
* `ADCT:art.129` — ICMS e ISS extintos a partir de 2033;
* `LC87:art.31-A` e `LC116:art.8-B` (incluídos pelos arts. 501 e 508 da LC 214) — redução de 10%, 20%,
  30% e 40% "das alíquotas previstas nas legislações [...] vigentes em 31 de dezembro de 2028";
  §§ 2º a 4º (LC 87) e 1º a 3º (LC 116): benefícios reduzidos na mesma proporção, salvo se já reduzidos
  proporcionalmente pela redução das alíquotas; LC 87, art. 31-A, § 1º, II: inclui as alíquotas das
  Resoluções 22/1989 e 13/2012 do Senado (interestaduais);
* `LC116:art.8-A` e `ADCT:art.88` — alíquota mínima do ISS de 2%; § 1º: vedado benefício que resulte em
  carga menor que a da alíquota mínima;
* `DEL406:art.9:par.1` e `par.3` — ISS do trabalho pessoal e das sociedades profissionais "por meio de
  alíquotas fixas ou variáveis", por profissional;
* `CF88:art.155:par.2:inc.VI` e `inc.VII` — alíquota interna não inferior à interestadual; diferencial
  de alíquota ao Estado de destino;
* `ADCT:art.134:par.3:inc.I` e `LC87:art.20:par.5` — saldo credor de ICMS do ativo permanente ao fim de
  2032, compensado com o IBS "pelo prazo remanescente, apurado nos termos do art. 20, § 5º" (CIAP: 1/48
  por mês, multiplicado pela proporção de saídas tributadas, saldo cancelado no 48º mês).

Alíquotas em basis points (1800 = 18%); valores em centavos; divisão inteira truncada, como nos demais
módulos. Os teoremas descrevem o modelo; as leituras alternativas de cada dispositivo estão marcadas
como `def` separadas, para que a escolha entre elas fique com a revisão jurídica.
-/

/-! ### 1. Fator de redução: ADCT art. 128 × LC 87, art. 31-A / LC 116, art. 8-B -/

/-- ADCT art. 128, I a IV: décimos da alíquota mantidos em cada ano (10 até 2028; art. 129: 0 a partir de 2033). -/
def decimosAdct (ano : Nat) : Nat :=
  if ano ≤ 2028 then 10 else if ano = 2029 then 9 else if ano = 2030 then 8
  else if ano = 2031 then 7 else if ano = 2032 then 6 else 0

/-- LC 87, art. 31-A, I a IV, e LC 116, art. 8-B, I a IV: percentual de redução no ano. -/
def reducaoPct (ano : Nat) : Nat :=
  if ano = 2029 then 10 else if ano = 2030 then 20 else if ano = 2031 then 30
  else if ano = 2032 then 40 else 0

def anoReducao (ano : Nat) : Prop := 2029 ≤ ano ∧ ano ≤ 2032

/-- Leitura do ADCT art. 128: proporção da alíquota "fixada na legislação" do próprio ano. -/
def aliqAdct (ano aLegislacao : Nat) : Nat := aLegislacao * decimosAdct ano / 10

/-- Leitura da LC 87, art. 31-A (e LC 116, art. 8-B): a alíquota vigente em 31/12/2028, menos a redução. -/
def aliqLc (ano a2028 : Nat) : Nat := a2028 - a2028 * reducaoPct ano / 100

/-- Os percentuais da LC e os décimos do ADCT são o mesmo cronograma: redução = 100% − décimos × 10%. -/
theorem cronograma_coincide (ano : Nat) (h : anoReducao ano) :
    reducaoPct ano + decimosAdct ano * 10 = 100 := by
  unfold anoReducao at h
  unfold reducaoPct decimosAdct
  have : ano = 2029 ∨ ano = 2030 ∨ ano = 2031 ∨ ano = 2032 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> decide

/-- Com a mesma alíquota-base, as duas leituras diferem no máximo por 1 bps (arredondamento: a LC subtrai a
redução truncada, o ADCT trunca a alíquota reduzida). -/
theorem leituras_mesma_base (ano a : Nat) (h : anoReducao ano) :
    aliqAdct ano a ≤ aliqLc ano a ∧ aliqLc ano a ≤ aliqAdct ano a + 1 := by
  unfold anoReducao at h
  unfold aliqAdct aliqLc reducaoPct decimosAdct
  have : ano = 2029 ∨ ano = 2030 ∨ ano = 2031 ∨ ano = 2032 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> simp <;> omega

/-- Alíquotas múltiplas de 10 bps (0,1 p.p.), que são as usuais, não têm diferença de arredondamento. -/
theorem leituras_iguais_multiplo_10 (ano a : Nat) (h : anoReducao ano) (h10 : a % 10 = 0) :
    aliqAdct ano a = aliqLc ano a := by
  unfold anoReducao at h
  unfold aliqAdct aliqLc reducaoPct decimosAdct
  have : ano = 2029 ∨ ano = 2030 ∨ ano = 2031 ∨ ano = 2032 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> simp <;> omega

/-- Base congelada (LC) × base corrente (ADCT): se a legislação estadual ou municipal elevar a alíquota em
pelo menos 0,1 p.p. depois de 2028, a leitura do ADCT dá alíquota maior que a da LC; se reduzir, menor. -/
theorem base_congelada_diverge (ano a2028 aNova : Nat) (h : anoReducao ano) :
    (a2028 + 10 ≤ aNova → aliqLc ano a2028 < aliqAdct ano aNova) ∧
    (aNova + 10 ≤ a2028 → aliqAdct ano aNova < aliqLc ano a2028) := by
  unfold anoReducao at h
  unfold aliqAdct aliqLc reducaoPct decimosAdct
  have : ano = 2029 ∨ ano = 2030 ∨ ano = 2031 ∨ ano = 2032 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> simp <;> omega

/-! ### 2. Alíquota mínima do ISS (LC 116, art. 8-A; ADCT, art. 88) × redução do art. 8-B -/

def pisoIssBps : Nat := 200

/-- O Município que estava no piso em 2028 fica abaixo dele em todos os anos de 2029 a 2032. -/
theorem iss_no_piso_fica_abaixo (ano : Nat) (h : anoReducao ano) : aliqLc ano pisoIssBps < pisoIssBps := by
  unfold anoReducao at h
  unfold aliqLc reducaoPct pisoIssBps
  have : ano = 2029 ∨ ano = 2030 ∨ ano = 2031 ∨ ano = 2032 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> decide

/-- Limiares exatos: a alíquota reduzida fica abaixo de 2% sse a alíquota de 2028 é menor que 2,22% (2029),
2,49% (2030), 2,85% (2031) ou 3,32% (2032). -/
theorem iss_abaixo_piso_limiares (a : Nat) :
    (aliqLc 2029 a < pisoIssBps ↔ a < 222) ∧ (aliqLc 2030 a < pisoIssBps ↔ a < 249) ∧
    (aliqLc 2031 a < pisoIssBps ↔ a < 285) ∧ (aliqLc 2032 a < pisoIssBps ↔ a < 332) := by
  unfold aliqLc reducaoPct pisoIssBps
  simp
  omega

/-- O mesmo vale na leitura do ADCT: no piso, 9/10 de 2% já é 1,8%. -/
theorem iss_no_piso_adct (ano : Nat) (h : anoReducao ano) : aliqAdct ano pisoIssBps < pisoIssBps := by
  unfold anoReducao at h
  unfold aliqAdct decimosAdct pisoIssBps
  have : ano = 2029 ∨ ano = 2030 ∨ ano = 2031 ∨ ano = 2032 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> decide

/-- Leitura alternativa: o piso do art. 8-A continua aplicável à alíquota reduzida. -/
def aliqIssComPiso (ano a2028 : Nat) : Nat := max pisoIssBps (aliqLc ano a2028)

/-- Com o piso preservado, o Município no piso não tem redução nenhuma: a redução do art. 8-B deixa de ser
proporcional entre Municípios. -/
theorem piso_preservado_anula_reducao (ano : Nat) :
    aliqIssComPiso ano pisoIssBps = pisoIssBps := by
  unfold aliqIssComPiso aliqLc reducaoPct pisoIssBps
  split <;> (try split) <;> (try split) <;> (try split) <;> simp <;> decide

/-! ### 3. Benefícios fiscais: proporcionalidade e dupla redução
(ADCT art. 128, §§ 1º e 3º; LC 87, art. 31-A, §§ 2º a 4º; LC 116, art. 8-B, §§ 1º a 3º)

Dois tipos de benefício, com carga por unidade de valor em escala exata (sem truncamento):
* redução de base de cálculo de `r` bps: carga = alíquota × (1 − r); o valor do benefício já cai com a
  alíquota ("já reduzido proporcionalmente por força da redução das alíquotas", LC 87, art. 31-A, § 4º);
* crédito presumido de `c` bps do valor da operação: carga = alíquota − c; o valor não depende da alíquota.

Com fator `d/10` (ADCT art. 128), a carga é "neutra" quando é `d/10` da carga de 2028. Escala: alíquota
`a` em bps × `d` (décimos) × base em 1/100000. -/

/-- Carga com redução de base, alíquota `a·d/10` e percentual de redução `r'` (em 1/100000 da base). -/
def cargaReducaoBase (a d rEscala : Nat) : Nat := a * d * (100000 - rEscala)

/-- Neutra: percentual mantido (`r` bps = `10·r` em 1/100000). É a regra do § 4º / ADCT § 3º. -/
def cargaRBNeutra (a d r : Nat) : Nat := cargaReducaoBase a d (10 * r)

/-- Dupla redução: o percentual também é reduzido na proporção `d/10` (`r·d` em 1/100000). -/
def cargaRBDupla (a d r : Nat) : Nat := cargaReducaoBase a d (d * r)

/-- A carga neutra é exatamente `d` décimos da carga de 2028 (fator 10). -/
theorem rb_neutra_proporcional (a d r : Nat) : cargaRBNeutra a d r * 10 = cargaRBNeutra a 10 r * d := by
  unfold cargaRBNeutra cargaReducaoBase
  rw [Nat.mul_right_comm a d, Nat.mul_right_comm a 10, Nat.mul_right_comm (a * (100000 - 10 * r)) d 10]

/-- Reduzir também o percentual da redução de base (ignorar o § 4º) sobretributa: com benefício `r > 0` e
fator `d < 10`, a carga fica acima da proporcional. -/
theorem rb_dupla_sobretributa (a d r : Nat) (ha : 0 < a) (hd : 0 < d) (hd10 : d < 10) (hr : 0 < r)
    (hr1 : r ≤ 10000) : cargaRBNeutra a d r < cargaRBDupla a d r := by
  unfold cargaRBNeutra cargaRBDupla cargaReducaoBase
  apply Nat.mul_lt_mul_of_pos_left
  · have : d * r < 10 * r := Nat.mul_lt_mul_of_pos_right hd10 hr
    omega
  · exact Nat.mul_pos ha hd

/-- Crédito presumido, em escala de bps × décimos: carga = a·d − c', saturada em zero. -/
def cargaCreditoPresumido (a d cEscala : Nat) : Nat := a * d - cEscala

/-- Neutra: o crédito presumido é reduzido na proporção (`c·d`); a carga é `d` décimos da de 2028. -/
theorem cp_reduzido_proporcional (a d c : Nat) :
    cargaCreditoPresumido a d (c * d) * 10 = cargaCreditoPresumido a 10 (c * 10) * d := by
  unfold cargaCreditoPresumido
  rw [← Nat.mul_sub_right_distrib, ← Nat.mul_sub_right_distrib, Nat.mul_right_comm (a - c) 10 d]

/-- Sem reduzir o crédito presumido (lê-lo como "já reduzido" pelo § 4º), a carga cai mais que a alíquota:
fica abaixo da proporcional sempre que há benefício e a carga de 2028 era positiva. -/
theorem cp_nao_reduzido_subtributa (a d c : Nat) (hd10 : d < 10) (hc : 0 < c) (hca : c < a) :
    cargaCreditoPresumido a d (c * 10) * 10 < cargaCreditoPresumido a 10 (c * 10) * d ∨ a * d ≤ c * 10 := by
  unfold cargaCreditoPresumido
  by_cases h : a * d ≤ c * 10
  · exact Or.inr h
  · left
    have h1 : (a * d - c * 10) * 10 = a * d * 10 - c * 100 := by
      rw [Nat.mul_sub_right_distrib]; omega
    have h2 : (a * 10 - c * 10) * d = a * d * 10 - c * 10 * d := by
      rw [Nat.mul_sub_right_distrib, Nat.mul_right_comm a 10 d]
    have h3 : c * 10 * d < c * 100 := by
      rw [Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_left (by omega) hc
    have h4 : c * 10 * d ≤ a * d * 10 := by
      rw [Nat.mul_right_comm c 10 d]
      exact Nat.mul_le_mul_right 10 (Nat.mul_le_mul_right d (Nat.le_of_lt hca))
    rw [h1, h2]
    omega

/-! ### 4. Alíquota interna × interestadual (CF, art. 155, § 2º, VI e VII; LC 87, art. 31-A, § 1º, II)

Com as alíquotas interestaduais das Resoluções do Senado reduzidas pelo mesmo percentual, a redução é
monótona: preserva a regra de que a interna não é inferior à interestadual, e o diferencial de alíquota
cai na mesma proporção (a menos de 1 bps de arredondamento). -/

theorem reducao_monotona (ano a b : Nat) (h : anoReducao ano) (hab : a ≤ b) : aliqLc ano a ≤ aliqLc ano b := by
  unfold anoReducao at h
  unfold aliqLc reducaoPct
  have : ano = 2029 ∨ ano = 2030 ∨ ano = 2031 ∨ ano = 2032 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> simp <;> omega

/-- CF art. 155, § 2º, VI, preservado: interna ≥ interestadual em 2028 implica o mesmo em cada ano. -/
theorem interna_nao_inferior_preservada (ano interna inter : Nat) (h : anoReducao ano) (hi : inter ≤ interna) :
    aliqLc ano inter ≤ aliqLc ano interna := reducao_monotona ano inter interna h hi

def difal (ano interna inter : Nat) : Nat := aliqLc ano interna - aliqLc ano inter

/-- CF art. 155, § 2º, VII: o diferencial reduzido difere da redução direta do diferencial em no máximo 1 bps. -/
theorem difal_proporcional (ano interna inter : Nat) (h : anoReducao ano) (hi : inter ≤ interna) :
    difal ano interna inter ≤ aliqLc ano (interna - inter) + 1 ∧
    aliqLc ano (interna - inter) ≤ difal ano interna inter + 1 := by
  unfold anoReducao at h
  unfold difal aliqLc reducaoPct
  have : ano = 2029 ∨ ano = 2030 ∨ ano = 2031 ∨ ano = 2032 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> simp <;> omega

/-! ### 5. ISS fixo das sociedades profissionais (DL 406, art. 9º, §§ 1º e 3º) × LC 116, art. 8-B

O DL 406 chama o ISS por profissional de "alíquotas fixas". Duas leituras do art. 8-B ("as alíquotas do
imposto serão reduzidas"):
* `fixoLiteral`: só alíquotas percentuais são reduzidas; o valor fixo por profissional não muda;
* `fixoReduzido`: o valor fixo também é "alíquota" e cai na mesma proporção. -/

def fixoLiteral (_ano valorFixo : Nat) : Nat := valorFixo
def fixoReduzido (ano valorFixo : Nat) : Nat := aliqLc ano valorFixo

/-- Na leitura literal, a sociedade profissional paga, por profissional, a redução que os demais contribuintes
recebem: excesso = valor × percentual do ano (truncado). -/
theorem fixo_literal_excesso (ano v : Nat) (h : anoReducao ano) :
    fixoLiteral ano v - fixoReduzido ano v = v * reducaoPct ano / 100 := by
  unfold anoReducao at h
  unfold fixoLiteral fixoReduzido aliqLc reducaoPct
  have : ano = 2029 ∨ ano = 2030 ∨ ano = 2031 ∨ ano = 2032 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> simp <;> omega

/-- Em 2032 o excesso é de 40%: R$ 1.000,00 fixos por profissional pagariam R$ 400,00 a mais que na leitura
proporcional. -/
theorem fixo_literal_2032 : fixoLiteral 2032 100000 - fixoReduzido 2032 100000 = 40000 := by decide

/-! ### 6. CIAP do ativo permanente ao fim de 2032 (LC 87, art. 20, § 5º × ADCT art. 134, § 3º, I)

Crédito `C` de entrada de bem do ativo permanente; `u = C/48` por mês (inciso I); em cada mês só se
apropria `u × p`, com `p` = proporção de saídas tributadas em bps (incisos II e III). Ao fim de 2032 já
correram `k` meses e restam `r` frações (`k + r = 48`).

O ADCT manda compensar com o IBS o "saldo [...] pelo prazo remanescente, apurado nos termos do art. 20,
§ 5º". Três leituras do saldo remanescente:
* `saldoNominal`: as `r` frações pelo valor nominal `u` (sem o fator `p`, que pressupõe saídas de ICMS);
* `saldoUltimoFator`: as `r` frações com o último fator de 2032;
* `saldoApropriado`: só o crédito já apropriado e não usado é "saldo credor existente ao final de 2032";
  as frações futuras se perdem. -/

def apropriado (u k p : Nat) : Nat := u * k * p / 10000
def saldoNominal (u r : Nat) : Nat := u * r
def saldoUltimoFator (u r p : Nat) : Nat := u * r * p / 10000
def saldoApropriado (_u _r : Nat) : Nat := 0

/-- Contrafactual: o bem continuaria gerando `u·p` por mês até o 48º mês (ICMS mantido). -/
def totalContinuacao (u k r p : Nat) : Nat := apropriado u k p + saldoUltimoFator u r p

/-- A leitura nominal nunca dá menos que a continuação do regime do ICMS, e dá mais quando há saídas não
tributadas (`p < 100%`) e frações remanescentes. -/
theorem nominal_ge_continuacao (u k r p : Nat) (hp : p ≤ 10000) :
    totalContinuacao u k r p ≤ apropriado u k p + saldoNominal u r := by
  unfold totalContinuacao saldoUltimoFator saldoNominal
  have : u * r * p / 10000 ≤ u * r := by
    apply Nat.div_le_of_le_mul
    rw [Nat.mul_comm 10000]
    exact Nat.mul_le_mul_left (u * r) hp
  omega

theorem nominal_gt_continuacao (u k r p : Nat) (hp : p < 10000) (hu : 0 < u) (hr : 0 < r) :
    totalContinuacao u k r p < apropriado u k p + saldoNominal u r := by
  unfold totalContinuacao saldoUltimoFator saldoNominal
  have hur : 0 < u * r := Nat.mul_pos hu hr
  have : u * r * p / 10000 < u * r := by
    apply Nat.div_lt_of_lt_mul
    rw [Nat.mul_comm 10000]
    exact Nat.mul_lt_mul_of_pos_left hp hur
  omega

/-- Com 100% de saídas tributadas as duas primeiras leituras coincidem. -/
theorem nominal_eq_ultimo_fator_integral (u r : Nat) : saldoUltimoFator u r 10000 = saldoNominal u r := by
  unfold saldoUltimoFator saldoNominal
  exact Nat.mul_div_cancel (u * r) (by decide)

/-- Na leitura restritiva, a perda é exatamente o que a continuação daria nas frações remanescentes. -/
theorem apropriado_perde_remanescente (u k r p : Nat) :
    totalContinuacao u k r p - (apropriado u k p + saldoApropriado u r) = saldoUltimoFator u r p := by
  unfold totalContinuacao saldoApropriado
  omega

/-! ### 7. Buscas -/

structure ResumoReducao where
  casos            : Nat
  difArredondamento : Nat  -- ADCT × LC com a mesma base diferem (1 bps)
  issAbaixoPiso    : Nat   -- (ano, alíquota de ISS) com alíquota reduzida < 2%
  interestadualViola : Nat -- interna reduzida < interestadual reduzida (esperado 0)
  deriving Repr

def buscaReducao : ResumoReducao := Id.run do
  let anos := [2029, 2030, 2031, 2032]
  let mut r : ResumoReducao := ⟨0, 0, 0, 0⟩
  for ano in anos do
    for a in (List.range 2301).filter (· ≥ 100) do
      r := { r with casos := r.casos + 1 }
      if aliqAdct ano a ≠ aliqLc ano a then r := { r with difArredondamento := r.difArredondamento + 1 }
      if a ≤ 500 && aliqLc ano a < pisoIssBps then r := { r with issAbaixoPiso := r.issAbaixoPiso + 1 }
      for inter in [400, 700, 1200] do
        if inter ≤ a && aliqLc ano a < aliqLc ano inter then
          r := { r with interestadualViola := r.interestadualViola + 1 }
  return r

#eval buscaReducao

-- Faixa de alíquotas de ISS (2% a 5%, de 0,1 em 0,1 p.p.) que cai abaixo do piso em cada ano.
#eval [2029, 2030, 2031, 2032].map fun ano =>
  (ano, ((List.range 31).map (fun i => 200 + 10 * i)).filter (fun a => aliqLc ano a < pisoIssBps))

-- CIAP: bem de R$ 48.000,00 (u = R$ 1.000,00) com `r` frações restantes e `p` de saídas tributadas:
-- (r, p, nominal, último fator, só apropriado)
#eval [(12, 10000), (12, 7000), (24, 5000), (36, 8000)].map fun (r, p) =>
  let u := 100000
  (r, p, saldoNominal u r, saldoUltimoFator u r p, saldoApropriado u r)

end BrTaxChecks.IcmsIss
