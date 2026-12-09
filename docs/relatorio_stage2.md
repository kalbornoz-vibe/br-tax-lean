# Relatório Etapa 2 — Busca de assimetrias (IBS/CBS, LC 214/2025)

Fonte: saídas dos `#eval` capturadas em `cd lean && lake build` (build concluído com sucesso) e uma busca auxiliar de máximos (`Argmax.lean`, no scratchpad) que reexecuta a grade de `CreditoPresumido.lean` para localizar as entradas dos piores casos.

**Ressalvas de escopo**

- **`SplitPayment.lean`** foi adicionado depois da primeira versão deste relatório. Os cenários de split payment (arts. 27–35 e 53) estão na seção 4.
- Os artigos citados são os que os próprios `.lean` atribuem a cada regra. Não foram reconferidos contra o texto legal.
- Os arts. 499–541 da LC 214 não constam do corpus.[^corpus] Os achados de vigência e transição que dependem de ultratividade ou de crédito de estoque são **condicionais**.
- As alíquotas de referência (CBS 8,80%, IBS 17,70%, PIS/COFINS 9,25%, ICMS/ISS 17,70%) são ilustrativas. Medem a ordem de grandeza, não a carga real.

---

## 1. Resumo geral por módulo

| Módulo | `#eval` | Cenários | Anomalias disparadas |
|---|---|---|---|
| `NaoCumulatividade` | `buscaAssimetrias` | 7.776 | **0** crédito > destaque; **0** crédito sem extinção; **0** perda involuntária; 120 anulações legítimas (art. 51); desvio máx. de arredondamento 1 centavo |
| `NaoCumulatividade` | `buscaCadeias3` | 22.680 | **0** crédito > tributo; **0** perda por ordem de estorno (A ou B); 156 cenários em que as ordens divergem (arredondamento, ver B5); 2.592 presumidos de transportador retidos (deliberado, B1); desvio máx. do presumido 0 |
| `CreditoPresumido` | matriz de elegibilidade | 20 linhas (4 fontes × 5 condições × 3 tipos) | Elegibilidade coerente com os arts. 168–171; ver B6 |
| `CreditoPresumido` | `busca` | 55.296 | Excesso de ressarcimento 13.824; ressarcimento sem lastro 4.352; estorno recalculado ≠ apropriado 5.856 (3.072 acima do crédito); resíduo de anulação 12.096; retido ≠ recalculado 6.976; assimetria por tipo de adquirente 6.720 (ressarcimento 528); **0** violações de cadeia; **0** ressarcimento acima do ressarcível |
| `Transicao` | cronograma 2026–2033 | 8 anos | 0 anomalias. Soma IBS + ICMS/ISS = 17,70% em 2029–2033 e CBS + IBS neutros em 2027–2028 |
| `Transicao` | `cargaTeste` (art. 344/347) | 10 | 0 desvios da carga-alvo |
| `Transicao` | vigência (art. 544) | 5 cláusulas, 43 artigos (499–541) | 5 artigos sem inciso explícito; 1 artigo em dois incisos; 3 dependências com **FALHA** |
| `Transicao` | viradas de ano | 7 viradas × 96 = 672 (24 distintos por virada, ver nota) | Perda sob política `original`: 88 em 2026→27 e 88 em 2032→33. Ganho sob `original`: 40 em 2026→27. Política `vigente` assimétrica: 88 em 6 das 7 viradas (528) |
| `Transicao` | saldos na virada, 240 parcelas, compensação 2026, `creditoNoAno` | ver §2 | saldo credor preso (PIS/COFINS 2026→27, ICMS 2032→33); resíduo de parcelas; 48/80 apurações com excedente; 1 incoerência de modelo |

Nota: em `resumoVirada` o laço `for _t in tiposAjuste` não usa o tipo de ajuste (devolução, cancelamento, bonificação, ajuste de preço). Os 96 casos são 24 distintos repetidos 4 vezes. Os tipos de ajuste ainda não foram diferenciados no modelo.

---

## 2. Classificação das anomalias

### [A] Assimetria real / brecha potencial

**A1. Virada dez/2026 → jan/2027: o estorno não acompanha o caixa** (`Transicao`, política `original`)
- Venda em dez/2026 com devolução em jan/2027 (arts. 343, 346, 348, I e § 1º; art. 542; art. 47, §§ 8º e 12; ADCT 125, § 1º e 126, II).
- **Perda:** o PIS/COFINS efetivamente pago (8,25% do valor, já líquido do 1,00% compensado por IBS/CBS) não tem estorno, porque a norma foi extinta em 1º/1/2027. São 88 dos 96 casos.
- **Ganho:** com IBS/CBS dispensado (`disp=true`), o estorno de 1,00% em jan/2027 não tem caixa correspondente. É crédito sem tributo recolhido. São 40 dos 96 casos.
- Sob a política `vigente` (estorno pela alíquota do ano do ajuste), o ganho sobe para 7,80% (compensado) ou 8,80% (dispensado).
- Condicional à leitura do regulamento e dos arts. 499–541.

**A2. Virada dez/2032 → jan/2033: ICMS/ISS não restituível** (`Transicao`)
- ICMS/ISS a 6/10 (10,62%) pago em dez/2032 e devolução em jan/2033, quando ICMS/ISS já foram extintos (art. 543; ADCT 129).
- Política `original`: perda de 10,62% do valor devolvido (88/96).
- Política `vigente`: ganho de 10,62%, pela diferença entre o IBS de 2033 (17,70%) e o de 2032 (7,08%).
- Condicional ao regime de ultratividade do ICMS/ISS.

**A3. Viradas 2028→29 a 2031→32: efeito cruzado entre tributos (política `vigente`)**
- A política `vigente` gera perda e ganho de 1,77% simultâneos (88/96), porque o IBS sobe e o ICMS/ISS cai.
- Os tributos não se compensam (art. 47, § 1º, I; ADCT 134 e 135).
- A política `original` zera o efeito. O achado mostra que a lei precisa fixar o estorno pela alíquota original (art. 47, §§ 8º e 12).

**A4. Lacunas de vigência/ultratividade** (`dependencias`, 3 FALHAS; art. 543 e art. 542)
- ADCT 134, § 3º, I (CIAP dos saldos de ICMS) precisa em 2033 do art. 20, § 5º da LC 87, vigente só até 2032.
- ADCT 134, § 2º (créditos reconhecidos após 2032) depende de legislação do ICMS que a LC 214 revoga em 1º/1/2033.
- ADCT 135 (créditos de PIS/COFINS "vigente na data da extinção") depende das Leis 10.637 e 10.833, revogadas em 1º/1/2027.
- Condicional: os arts. 499–541 podem trazer a ultratividade.

**A5. Inconsistência de inciso no art. 544** (`Transicao`)
- Os arts. 501, 503, 508, 535 e 536, dentro do intervalo 499–541, caem no inciso VI residual (2026). Os arts. vizinhos estão no inciso III (2027).
- Para os arts. 501 e 508 (redução de ICMS/ISS 2029–2032) não há efeito econômico, porque são exigidos só em 2029. Vale conferir se a omissão no inciso III é intencional.

**A6. Saldo credor preso e descasamento de estoque na virada** (`Transicao`)
- Compra em dez/2026 com revenda em jan/2027, margem de 10% sobre custo de R$ 10.000:
  - saldo credor de PIS/COFINS **preso** de R$ 925 (nunca zera, `margemMinima = none`);
  - sem crédito de entrada de CBS/IBS em 2026 (alíquota de teste), a revenda paga CBS de R$ 957 + IBS de R$ 11 sem crédito do estoque.
- Em 2032→33 o ICMS/ISS deixa R$ 1.062 de saldo credor preso e o IBS custa R$ 1.239.
- A margem mínima para não deixar saldo credor de ICMS/ISS sobe de 11,15% (2028→29) para 12,50%, 14,30% e 16,70%.
- Depende dos créditos de estoque (arts. 499–541) e do ADCT 134 e 135.

**A7. Compensação 2026 com retenção simultânea** (`Transicao`, art. 348, I e II)
- Em 28 de 80 apurações há excedente de IBS/CBS (ressarcimento em 60 dias) e saldo credor de PIS/COFINS ao mesmo tempo. O Fisco devolve um tributo e mantém preso o crédito de outro.

**A8. Crédito presumido sem lastro no ano de 2026** (`Transicao`, `creditoNoAno`)
- `creditoApropriavel` não conhece o ano. Em 2026 ele calcula R$ 476,19 de presumido sobre R$ 10.000 (5%/(1+5%)), mas o art. 544, III só produz efeitos dos arts. 168–171 em 2027.
- É uma incoerência de modelagem, não ambiguidade da lei. O modelo precisa de guarda de vigência.

**A9. Ressarcimento "sem lastro" após estorno posterior** (`CreditoPresumido`, 4.352 cenários, máximo de R$ 132,48)
- O art. 53 não fixa a ordem entre classes de crédito. O modelo assume que os créditos não ressarcíveis absorvem os débitos primeiro.
- O presumido dedutível (arts. 169, § 7º, 170 e 171, § 2º) absorve o débito e libera o crédito financeiro para ressarcimento. Depois, a devolução de compra ou a perda (art. 47, §§ 6º e 12) estorna o presumido. O ressarcimento já pago perde o lastro.
- **Premissa dependente:** a Seção X (condições do ressarcimento) não consta do corpus.

**A10. Estorno recalculado pelo percentual do ano seguinte** (`CreditoPresumido`, 5.824 cenários, máximo de R$ 78,00; 3.072 acima do crédito apropriado)
- Os arts. 168, § 4º, 170, § 2º e 171, § 1º mudam o percentual por ano. Se a devolução é estornada pelo percentual novo, o estorno passa do crédito apropriado.
- Nos dados, os percentuais só sobem, então o desvio é sempre contra o contribuinte (débito líquido indevido). Se o percentual caísse, o sentido se inverteria (não testado).
- A lei é silente sobre o percentual aplicável ao estorno.

### [B] Efeito deliberado da lei / arredondamento

- **B1. Vedação de ressarcimento em dinheiro** (13.824 cenários; transportador 6.912, resíduos 4.608, usado 2.304; rural 0). Arts. 169, § 7º, 170, § 2º e 171, § 2º. Excesso máximo de R$ 264,98 em relação ao "saldo integral", que é a distinção legal. 2.592 cenários de `NaoCumulatividade` retêm o presumido de transportador.
- **B2. Resíduo de anulação do art. 51** (12.096 cenários, máximo de 4 centavos). Anulado + mantido ≠ apropriado, por truncamento.
- **B3. Retido ≠ recalculado sobre o remanescente** (6.976 cenários, máximo de 2 centavos).
- **B4. Estorno recalculado com percentual inalterado** (32 cenários, máximo de 1 centavo).
- **B5. Arredondamento em `NaoCumulatividade`:** divisão da operação em duas partes (máximo de 1 centavo). 156 cenários em que as ordens de estorno A e B divergem. Nenhum tem perda positiva de crédito legítimo; a divergência indica que pelo menos uma ordem retém crédito acima do valor exato, provavelmente por truncamento. A magnitude não é registrada pelo `#eval`, então vale conferir se fica em poucos centavos na Etapa 3.
- **B6. Presumido e ressarcimento diferentes por tipo de adquirente** (6.720 e 528 cenários). Decorre da elegibilidade: art. 170 exige destinação final, art. 171 exige revenda, art. 168, § 9º trata da cooperativa. A parte "revendedor puro não elege resíduos" é premissa do modelo ("não literal na lei").
- **B7. Anulações legítimas** (120 cenários, art. 51) e **parcelas de 240 meses** (ADCT 134, § 3º, II). Em R$ 10.000,00 de saldo sobram 160 centavos sem parcela. Saldo menor que 240 centavos não gera nenhuma parcela. O resíduo é arredondamento; a lei não prevê o destino do resto.
- **B8. Neutralidade confirmada.** Sem desvios em `cargaTeste`, no cronograma, na soma IBS + ICMS/ISS e em `sem_lacuna_de_materia`.

---

## 3. Top 3 cenários críticos para a Etapa 3

### 3.1 Virada dez/2026 → jan/2027 (A1; `Transicao`)

| Item | Valor |
|---|---|
| Entrada | Venda de R$ 10.000,00 (1.000.000 centavos) em dez/2026; devolução integral (10.000 bps) em jan/2027 |
| Alíquotas 2026 | CBS 0,90% + IBS 0,10% (teste); PIS/COFINS 9,25%; ICMS/ISS 17,70% |
| Alíquotas 2027 | CBS 8,70% + IBS 0,10%; PIS/COFINS 0% |
| Caixa de 2026 (compensado) | PIS/COFINS R$ 825 (9,25% − 1,00% compensado); CBS R$ 90; IBS R$ 10 |
| Política `original` | **perda de R$ 825** (PIS/COFINS sem estorno); ganho de R$ 0 |
| Política `original`, dispensado | **perda de R$ 925** e **ganho de R$ 100** (estorno de CBS/IBS sem caixa) |
| Política `vigente` | perda de R$ 825 e **ganho de R$ 780** (estorno a 8,80% contra 1,00% pago) |
| Política `vigente`, dispensado | perda de R$ 925 e **ganho de R$ 880** |
| Para a Etapa 3 | Provar que o estorno `original` (proporcional ao débito) nunca excede o caixa de cada tributo e que a perda de PIS/COFINS é sempre ≥ 0. Verificar o que ocorre sob a política `vigente` nas demais viradas (A3). |

### 3.2 Presumido dedutível absorve o débito e libera ressarcimento do crédito financeiro (A9; `CreditoPresumido`)

| Item | Valor |
|---|---|
| Entrada | Bem usado (art. 171), adquirente comercial, valor R$ 999,99 (99.999 centavos), insumos tributados de 50% do valor |
| Percentuais | IBS 17,70% e CBS 8,80% (inalterados no ano seguinte) |
| Saída e margem | Revenda tributada, sem margem; sem anulação (sb = 0) |
| Evento | Devolução de compra de 100% no período seguinte |
| Presumido apropriado | IBS R$ 176,99 + CBS R$ 87,99 = **R$ 264,98** (só dedução; art. 171, § 2º) |
| Crédito financeiro | IBS R$ 88,49 + CBS R$ 43,99 = R$ 132,48 |
| Débito de E2 | IBS R$ 176,99 + CBS R$ 87,99 |
| Ressarcimento legal, período 1 | R$ 132,48 (o presumido absorve todo o débito) |
| Ressarcimento legal, período 2, após o estorno do presumido | R$ 0 |
| **Distorção** | **R$ 132,48 pago sem lastro** (IBS R$ 88,49 + CBS R$ 43,99) |
| Para a Etapa 3 | Formalizar a ordem do art. 53 e provar que o ressarcimento acumulado ≤ crédito ressarcível líquido de estornos. Hoje não há `theorem` que exclua essa sequência. Depende da Seção X do ressarcimento. |

### 3.3 Estorno recalculado com percentual do ano seguinte (A10; `CreditoPresumido`)

| Item | Valor |
|---|---|
| Entrada | Resíduos (art. 170), agroindústria, valor R$ 999,99 (99.999 centavos) |
| Percentuais | Ano da aquisição: IBS 5,20% e CBS 7,00%. Ano seguinte: IBS 13,00% e CBS 7,00% (2032→2033) |
| Evento | Devolução de compra de 100% |
| Presumido apropriado (IBS) | **R$ 51,99** |
| Estorno proporcional (IBS) | R$ 51,99 |
| Estorno recalculado pelo percentual novo (IBS) | **R$ 129,99** |
| **Distorção** | **R$ 78,00 de estorno acima do crédito apropriado** (CBS sem distorção) |
| Variante, produtor rural (art. 168, § 4º) | IBS 3,00% → 5,00% e CBS 2,00% → 3,50%. Apropriado R$ 29,12 + R$ 19,60. Estorno recalculado R$ 47,61 + R$ 33,81. **Distorção de R$ 32,70** |
| Para a Etapa 3 | Fixar por `theorem` que o estorno é proporcional ao crédito apropriado (≤ `cpNet`). Verificar o caso de percentual decrescente, que a grade atual não cobre. |

### Candidatos secundários

- **Virada 2032→33** (A2 e A6): perda ou ganho de R$ 1.062 por R$ 10.000, mais R$ 1.062 de saldo credor de ICMS preso.
- **Falhas de vigência de ADCT 134 e 135** (A4), a verificar contra os arts. 499–541.
- **Cobertura:** o split payment está modelado em `SplitPayment.lean` (seção 4).

---

## 4. Split payment e extinção do débito (`SplitPayment`, LC 214 arts. 27–35 e 53)

Fonte: `lcp214_split_payment.txt`, `dec12955_split_payment_refs.txt` e os `#eval` `buscaSplit`, `buscaDevolucao` e `buscaParcial` (`lake build` concluído).

**Numeração dos artigos.** O texto do corpus difere da numeração do pedido. O procedimento **padrão** é o art. 32, o **simplificado** é o art. 33 (opcional, percentual preestabelecido) e o art. 31 é a regra geral do split. O recolhimento pelo **adquirente** é o inciso IV do art. 27, que remete ao art. 36 (não consta do corpus; só o Decreto 12.955, art. 36). O art. 34 trata de parcelas, antecipação de recebíveis e saldo a recolher. O modelo segue o texto do corpus.

**Modelo.** Seis modalidades (art. 27), com imputação cronológica (compensação, pagamento) ou vinculada à operação (split, adquirente). A retenção padrão é `min(parte, débito − extinto)` (art. 32, § 3º; parcelas proporcionais, art. 34, II). A retenção simplificada é `valor × pct` (art. 33, §§ 1º e 2º, III). A compensação segue o art. 53, II, com os débitos de documentos anteriores primeiro.

**Teoremas provados:** a retenção padrão nunca excede o débito restante nem a parcela; o simplificado não gera crédito ao adquirente (art. 33, § 7º, II); sem extinção do débito não há crédito de fornecedor regular (cruzamento com `NaoCumulatividade`); o split é sempre vinculado à operação.

### Resultados da busca

| Busca | Cenários | Resultado |
|---|---|---|
| `buscaSplit` | 20.800 | Retenção padrão acima do débito: **0**. Resíduo de truncamento por parcela: 14 cenários, máximo de 9 centavos. Caixa retido acima da referência (só compensação) com saldo credor: 1.024, máximo R$ 264,99. Mesma operação com caixa diferente conforme a data de liquidação (k = 0 contra k = n): 128 |
| `buscaSplit`, simplificado | | Sub-retenção (retido < débito): 122. Sobre-retenção: 48. A ordem entre simplificado e compensação altera o saldo credor final em 1.520 cenários, máximo R$ 399,99 |
| `buscaSplit`, crédito | | Crédito booleano (art. 47) menor que o retido: 14 cenários, máximo R$ 264,98 |
| `buscaDevolucao` | 1.200 | Retenção acima do débito remanescente: 301, máximo R$ 264,99. Débito remanescente sem retenção: 176, máximo 11 centavos |
| `buscaParcial` | 25 | Resíduo de truncamento em pagamento parcial: 13, máximo 9 centavos |

### [A] Assimetrias

**S1. Retenção com saldo credor acumulado: caixa preso** (art. 32, § 3º x art. 53, II)
- Na liquidação, o débito ainda não foi compensado. A compensação só ocorre na apuração, então a retenção cobra o débito integral mesmo que o saldo credor o cubra.
- A retenção extingue o débito vinculado à operação (art. 27, par. único, II). Os créditos não são consumidos e ficam como saldo credor. O fornecedor troca caixa por crédito: 1.024 cenários, até R$ 264,99 por operação de R$ 999,99.
- O art. 29, § 1º só devolve se o contribuinte pagar a mais, e o art. 32, § 4º, II, b só cobre a falha de consulta. O texto da LC não traz devolução do caixa retido quando existe saldo credor. Sobra o ressarcimento, que depende da Seção X (fora do corpus).
- O art. 53, § 2º veda correção monetária. O crédito preso perde valor real.
- **Condicional:** a Seção X e o regulamento podem prever a liberação.

**S2. O momento da liquidação muda o caixa** (128 cenários)
- Com o mesmo débito e o mesmo crédito, se todas as parcelas liquidam depois do fechamento do período, a compensação extingue o débito antes e a retenção é zero. Se liquidam antes, retém integralmente.
- A diferença é o prazo de recebimento, não a carga tributária.

**S3. Ordem entre o simplificado e a compensação** (1.520 cenários, até R$ 399,99)
- O art. 33, § 3º, II usa o valor retido para pagar débitos não extintos no final do período. O art. 53, II usa os créditos para os mesmos débitos. A lei não fixa a ordem.
- Se o simplificado vem primeiro, o caixa é consumido e o crédito é preservado. Se a compensação vem primeiro, o retido sobra e volta ao fornecedor em 3 dias úteis (§ 4º).
- Pela ordem do modelo (retido primeiro), o fornecedor com crédito perde caixa. É uma lacuna a verificar no regulamento.

**S4. Retenção do simplificado sem relação com o débito** (§ 2º, III)
- Sub-retenção: o saldo vira "saldo a recolher" (art. 34, IV). Sobre-retenção: o excedente só volta em 3 dias úteis após a apuração (§ 4º), com capital parado até lá.
- O simplificado não dá crédito ao adquirente regular (§ 7º, II), mesmo com o caixa retido. O § 2º-A leva à opção pelo simplificado sempre que o originador não informar IBS/CBS. Então um adquirente regular perde crédito por omissão de dados do originador.

**S5. Resíduo de truncamento nas parcelas** (14 cenários, até 9 centavos; pagamento parcial: 13 de 25)
- O art. 34, II manda reter de forma proporcional em todas as parcelas, sem regra de arredondamento. Truncar deixa centavos como saldo a recolher (art. 34, IV).
- Com a regra booleana de extinção do art. 47, caput, qualquer centavo restante deixa o débito "não extinto" e **o crédito do adquirente cai a zero** (até R$ 264,98 por centavos de resíduo).
- Mitigação: o Decreto 12.955, art. 26, § 4º, II dá ao adquirente o valor integral do recolhimento. Isso exige modelar a extinção parcial, que o `NaoCumulatividade` hoje faz como booleano.

**S6. Devolução depois da retenção** (301 cenários, até R$ 264,99; falta de até 11 centavos)
- Estorno do débito pelo art. 47, § 8º. O retido acima do débito remanescente não tem via de devolução prevista na LC 214. O art. 32, § 4º, II, b só trata a falha de consulta, e o Decreto 12.955, art. 35, III diz que o prestador de pagamento não devolve valores recolhidos a maior.
- Nas parcelas restantes, o truncamento deixa até 11 centavos de débito sem retenção.

### [B] Efeitos deliberados ou de arredondamento
- O split nunca retém além do débito restante (0 de 20.800).
- A modalidade do adquirente (art. 27, IV) preserva o crédito do fornecedor e transfere o caixa ao Fisco da mesma forma que o split padrão. A busca a mistura com o split padrão em S1.

### Limites da modelagem
- Um fornecedor, um tributo, parcelas iguais. Sem juros, multa nem antecipação de recebíveis (art. 34, III).
- A Seção X (ressarcimento), o art. 36 e os atos conjuntos não constam do corpus. S1, S3 e S6 dependem deles.
- A divisão do caixa preso entre split padrão e adquirente não é apresentada separadamente.

### Para a Etapa 3
Provar a conservação "caixa retido + crédito usado = débito" por modalidade, formalizar a extinção parcial (substituindo o booleano de `NaoCumulatividade`) e fixar um teorema da ordem de imputação entre o art. 33, § 3º, II e o art. 53, II.

---

[^corpus]: A lacuna de corpus citada neste relatório (arts. 499–541, Seção X, arts. 29, 36 e 45 da LC 214 e dispositivos correlatos do Decreto 12.955) foi encerrada na Etapa 3. Ver `relatorio_final_lexifina_br.md`, seções 4-A e 4-B.
