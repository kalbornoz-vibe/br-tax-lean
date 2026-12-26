# Relatório Final: Auditoria Formal da LC 214/2025 e Normas Conexas (LexiFina BR)

Este relatório consolida as três etapas: extração e triagem (Etapa 1), busca exaustiva de assimetrias (Etapa 2) e provas universais em Lean 4 (Etapa 3). Fontes: `docs/relatorio_stage1.md`, `docs/relatorio_stage2.md` e `lean/BrTaxChecks/`.

**Estado da verificação formal.** `cd lean && lake build` compila os 13 módulos (os 12 originais e `IcmsIss`) com saída 0. Depois deste relatório entraram `Lindb` e `ModeloDecisao`, com 48 teoremas, descritos em [`docs/modelo_decisao.md`](docs/modelo_decisao.md), e 13 módulos por tributo federal, com 41; as contagens abaixo não os incluem. Há 226 declarações `theorem` (as 205 originais e 21 de `IcmsIss`); 6 delas (`t1r_*`) reexportam teoremas de `TransicaoPisCofins`, logo 220 enunciados distintos. `scripts/check_axioms.py` percorre todos os teoremas do namespace `BrTaxChecks` (inclusive os lemas de equação gerados pelo Lean) e confirma que nenhum usa `sorryAx`, `native_decide` (`Lean.ofReduceBool`) ou axioma fora de `propext`, `Quot.sound` e `Classical.choice`. Toolchain: Lean 4.16.0, sem Mathlib (provas por `omega`, `simp` e indução).

**Revisão de 23/12/2026.** (i) O parser foi corrigido e a Etapa 1 refeita: dos 101 defeitos da versão anterior, 94 eram artefatos da extração (seção 2). (ii) O corpus ganhou as normas gerais de ICMS e ISS (LC 87, LC 116, LC 160, LC 24, DL 406 e LC 192), com vigência de cada dispositivo e grafo de remissões, e o módulo `IcmsIss` cruza essas normas com o ADCT (seção 4-D). (iii) A auditoria das subtrações em `Nat` está em `docs/auditoria_nat.md`.

---

## 1. Metodologia

1. **AST do Planalto.** O texto consolidado de CTN, LC 214/2025, Decreto 12.955 e ADCT foi parseado em um registro de dispositivos com ID estável (`LEI:art.N:par.N:inc.N`). Resultado: **13.367 nós** (hoje em `data/ast_json/nodes/`).
2. **Triagem por Haiku.** Regras determinísticas apontaram candidatos a defeito (numeração duplicada, remissão a dispositivo inexistente ou revogado, parêntese desbalanceado): `candidates.json` tem **5.646** entradas e `suspicious_candidates.json` tem **383**. O Haiku classificou os candidatos e propôs o dispositivo de destino (`triage_progress.json`). O resultado consolidado em `docs/relatorio_stage1.md` são **101 defeitos**.
3. **Verificação formal em Lean 4.** Os dispositivos de não cumulatividade (arts. 47–56), crédito presumido (arts. 168–171), transição (arts. 342–370, 542–544, ADCT 125–135) e split payment (arts. 27–35, 53) foram formalizados como funções sobre inteiros (centavos e basis points). Cada módulo roda uma busca exaustiva por `#eval` (Etapa 2). Os achados foram então generalizados em teoremas para todo `V` (Etapa 3).

**Limites.** (i) Os arts. 499–541 da LC 214 e a Seção X (arts. 39 e 40, ressarcimento) foram lidos depois da Etapa 3 (`lcp214_arts_499_541.txt`, `lcp214_secao_x.txt`): os arts. 499–541 só alteram outras leis e **não contêm** regra que feche as brechas dos Teoremas 1, 2 ou 4; o art. 39 as atenua nas condições da seção 4-A. A ressalva de "trecho fora do corpus" deixou de valer: os arts. 29, 36 e 45 da LC 214 e os dispositivos correlatos do Decreto 12.955 também foram lidos (seção 4-B), e a análise do corpus está fechada. (ii) As alíquotas de referência (CBS 8,80%, IBS 17,70%, PIS/COFINS 9,25%, ICMS/ISS 17,70%) são ilustrativas. (ii-b) Premissas e pontos fora do corpus dos módulos novos: alíquota de PIS/COFINS-Importação (`pcImportPago` é entrada; nas buscas usa-se 9,25% ilustrativo); fração de PIS/COFINS no DAS do Simples (ilustrativa, 150 bps); PIS de 0,65% do regime cumulativo (MP 2.158-35/Lei 9.715); alíquotas *ad rem*, índice de preço e fórmula do `VRBM` de combustíveis; alínea "b" truncada na fonte em planos de saúde (`proporcaoBps`); inexistência de carregamento no art. 192 (premissa contrariada pelo art. 301; ver seção 4-C) e rateio proporcional do tributo em serviços financeiros; estorno do estoque de abertura previsto só no Decreto 12.955, art. 611; regra equivalente de estorno de comprador não cumulativo, que pode existir fora do corpus. (iii) Os teoremas valem para o modelo; que o modelo reproduza a lei é premissa dos módulos, e a conferência dos artigos citados contra o texto legal não foi refeita.

---

## 2. Etapa 1: defeitos formais

A versão anterior desta seção apresentava 101 defeitos (CTN 40, LC 214 40, Decreto 12.955 21). A revisão mostrou que eram, quase todos, artefatos do parser:

- HTML malformado no CTN (`<b><p></b>`, `</font></font>`) apagava os cabeçalhos dos arts. 104, 112, 133, 144, 162, 164, 173 e 187, e os incisos e parágrafos eram pendurados no artigo anterior. Daí os "dispositivos atribuídos ao artigo errado" e boa parte das colisões de ID.
- A regex só capturava o sufixo colado ao número (`Art. 26-A`); com o ordinal no meio (`Art. 7º-A`, `§ 1º-A`, `Art. 8 o -A`), o sufixo se perdia. Daí as 40 "duplicatas por perda do sufixo".
- O título do ADCT aparece no índice da CF; a CF/88 inteira era rotulada como ADCT (206 IDs duplicados, excluídos do relatório antigo).
- A remissão quebrada do `LCP214:art.517` comparava a LC 123 com o trecho parcial citado, não com a LC 123.

Conferidos contra o registro novo, 94 dos 96 achados de numeração duplicada desaparecem (em 56 deles o destino indicado pelo classificador agora existe), 2 persistem e os 4 parênteses desbalanceados foram reclassificados pela triagem nova. Os IDs ativos duplicados caem de 291 para 14.

Refeita com o parser corrigido sobre 14 normas (16.866 nós; 6.259 candidatos; 87 após o pré-filtro), a triagem atribui **1 achado ao texto legal** e 32 a artefatos de extração. O achado é a remissão do `LC87:art.20:par.4` à "forma do art. 28", sendo o `LC87:art.28` vetado; foi conferido no registro, e sua relevância jurídica fica para a revisão. Detalhes em `docs/relatorio_stage1.md`.

**Lição metodológica.** O classificador (Haiku) racionalizou as falhas do parser como defeitos da lei, com explicações plausíveis. A categoria `extraction_artifact` foi acrescentada ao prompt, e testes de regressão (`tests/test_parser.py`) fixam cada correção.

---

## 3. Etapa 2: simulações

Total de execuções por `#eval`: cerca de **108,6 mil** (≈ 110 mil), sem contar as 20 linhas da matriz de elegibilidade e verificações pontuais.

| Módulo | Busca | Cenários | Principais resultados |
|---|---|---|---|
| `NaoCumulatividade` | `buscaAssimetrias` | 7.776 | 0 crédito > destaque; 0 crédito sem extinção; 0 perda involuntária; 120 anulações legítimas (art. 51); desvio máximo de arredondamento 1 centavo |
| `NaoCumulatividade` | `buscaCadeias3` | 22.680 | 0 crédito > tributo; 156 cenários em que a ordem de estorno altera o resultado (arredondamento); 2.592 presumidos de transportador retidos (deliberado, art. 169, § 7º) |
| `CreditoPresumido` | `busca` | 55.296 | Ressarcimento sem lastro: 4.352 (máx. R$ 132,48). Estorno recalculado ≠ apropriado: ≈ 5,8 mil (3.072 acima do crédito apropriado). Excesso de ressarcimento (vedações): 13.824 (deliberado). 0 violações de cadeia |
| `Transicao` | viradas de ano | 672 | Política `original`: perda em 88 de 96 casos em 2026→27 e 2032→33; ganho em 40 de 96 em 2026→27. Política `vigente`: assimétrica em 6 das 7 viradas |
| `Transicao` | demais | cronograma (8 anos), `cargaTeste` (10), apurações (80), 240 parcelas | Neutralidade de carga confirmada; 3 dependências com FALHA (ADCT 134, §§ 2º e 3º, I; ADCT 135); 5 artigos sem inciso no art. 544; 28 de 80 apurações com excedente de IBS/CBS e saldo credor de PIS/COFINS simultâneos; presumido calculado em 2026 sem lastro de vigência |
| `SplitPayment` | `buscaSplit` | 20.800 | 0 retenção acima do débito; caixa preso com saldo credor: 1.024 (máx. R$ 264,99); ordem simplificado × compensação: 1.520 (máx. R$ 399,99); resíduo de truncamento: 14 (máx. 9 centavos) |
| `SplitPayment` | `buscaDevolucao` | 1.200 | Retenção acima do débito remanescente: 301 (máx. R$ 264,99); falta de retenção: 176 (máx. 11 centavos) |
| `SplitPayment` | `buscaParcial` | 25 | Resíduo em pagamento parcial: 13 (máx. 9 centavos) |
| `TransicaoPisCofins` | matriz art. 379, estoque, parcelas, 1/48 | ≈ 70 (12 venda × leitura; 35 empresa × item) | Sem art. 379: perda em 8 de 12. Com art. 379: ganho 9, neutro 3, perda 0 |
| `BensImoveis` | alienação, permuta, parcelas, locação, distrato, rotas | 2.432 | 0 base > valor; 0 crédito > tributo; permuta sem dedução: 32 de 115 com dupla tributação; regular × regular: 45 de 115 |
| `Combustiveis` | revenda mista, exercícios, mista entre exercícios | 4.880 | 0 crédito acima do tributo; critério NF × físico diverge em 1.584 de 3.888; 810 de 864 divergem entre exercícios |
| `PlanosSaude` | sinistralidade, glosas | 552 | Base negativa em 78 de 120 séries; piso zero sobretributa em 35; nenhum tratamento de glosa é exato para as duas origens |
| `ZFM_ALC` | cadeia F → I → C (IBS e CBS), estornos | 110.952 (55.296 × 2 + 360) | Receita líquida negativa em todas as exportações (13.824 por tributo); estorno recalculado ≠ apropriado em 160 de 360 |
| `ServicosFinanceiros` | compensação, mista, devolução, seguro | 12.458 | Crédito do tomador > tributo do banco em 358 (alocado); saldo carregado perdido em 4.148 de 7.000 |

Com os 6 módulos novos o total passa de ≈ 108,6 mil para ≈ 240 mil execuções (≈ 131,3 mil novas; ZFM contada por tributo).

Os resultados classificados como **deliberados ou de arredondamento** (vedação de ressarcimento, anulação do art. 51, neutralidade da transição) não geram recomendação. As **assimetrias reais** (A1, A2, A9, A10, S1, S5, S6) viraram os 5 teoremas abaixo. A3 (efeito cruzado da política `vigente`), A4 (dependências de vigência), A5 (art. 544), S2, S3 e S4 seguem como achados da Etapa 2, sem prova nesta etapa.

---

## 4. Etapa 3: cinco teoremas provados

Todos em `lean/BrTaxChecks/TeoremasBrechas.lean`, sem `sorry`. A aritmética do modelo trunca, então **a conclusão estrita (`> 0`) exige um piso de `V`** (valores menores somem no truncamento); a conclusão não estrita vale para todo `V`.

### Teorema 1: virada dez/2026 → jan/2027 (EC 132, art. 2º, § 4º; LC 214, arts. 542–544)

Venda em dez/2026 e devolução integral em jan/2027, política `original`.

| Teorema | Enunciado (qualquer `V`, em centavos) |
|---|---|
| `t1_estorno_pis_cofins_nulo` | O estorno de PIS/COFINS em jan/2027 é 0 (extinto em 1º/1/2027, art. 542) |
| `t1_perda_compensado` | Perda = `V·925/10000 − (V·90/10000 + V·10/10000)` |
| `t1_perda_ganho_dispensado` | Perda = `V·925/10000`; ganho sem caixa = `V·90/10000 + V·10/10000` |
| `t1_sem_ganho_compensado` | Com compensação, ganho = 0 |
| `t1_perda_positiva` / `t1_ganho_positivo` | Perda > 0 para `V ≥ 13`; ganho > 0 para `V ≥ 112` |
| `t1_valores_10000` | R$ 10.000,00: perda R$ 825,00 (compensado) ou R$ 925,00 (dispensado); ganho R$ 100,00 |

**Leitura.** O contribuinte perde o PIS/COFINS efetivamente pago, e, se IBS/CBS foi dispensado em 2026, estorna crédito de IBS/CBS que nunca teve caixa.

**Recomendação.** Regulamentar a devolução de operação de dez/2026 ocorrida em 2027 de forma expressa: (a) restituição do PIS/COFINS pago, com base nas Leis 10.637 e 10.833 (os arts. 499–541 não preveem ultratividade); (b) estorno de IBS/CBS limitado ao caixa efetivamente recolhido, quando houve dispensa (art. 348, § 1º). Confirmado: os arts. 499–541 não trazem essa regra (ver seção 4-A).

#### Teorema 1 revisto: art. 379 e os 34 teoremas de `TransicaoPisCofins.lean`

**Correção de premissa.** Quem revoga a Lei 9.718 (arts. 2º a 8º-B) e os dispositivos das Leis 10.637 e 10.833 é o art. 542 (X, XVIII, XXI), com efeitos de 1º/1/2027 (art. 544, III). Os arts. 378 a 383 caem no inciso VI do art. 544 (efeitos desde 1º/1/2026). A seção 4-A só varreu os arts. 499–541; o **art. 379** (fora dessa faixa) dá ao vendedor, na devolução recebida a partir de 1º/1/2027 de venda anterior, crédito de CBS "correspondente ao valor das contribuições [...] que tenham incidido", só contra CBS, sem ressarcimento (parágrafo único), extinto em 5 anos (art. 383). A recomendação (a) do Teorema 1 fica, portanto, em boa parte atendida pelo texto.

R$ 10.000,00, ganho (+) ou perda (−), em R$:

| Perfil / situação | Sem art. 379 | Com 379, "incidido" = bruto | Com 379, "incidido" = pago |
|---|---|---|---|
| Não cumulativo, IBS/CBS compensado | −825,00 | +100,00 | 0 |
| Não cumulativo, dispensado | −825,00 | +100,00 | +100,00 |
| Cumulativo, compensado | −265,00 | +100,00 | 0 |
| Cumulativo, compensado, regime de caixa, devolução antes do recebimento | 0 | +365,00 | 0 |
| Cumulativo, dispensado | −265,00 | +100,00 | +100,00 |
| Cumulativo, dispensado, regime de caixa | +100,00 | +465,00 | +100,00 |

Teoremas (34), por bloco:

| Bloco | Teoremas | Resultado |
|---|---|---|
| Devolução (10) | `t1b_sem379_compensado`, `t1b_sem379_dispensado`, `kTeste_le`, `t1b_com379_bruta_compensado`, `t1b_com379_pago_compensado`, `t1b_com379_dispensado`, `t1b_caixa_pendente_bruta`, `t1b_caixa_pendente_pago`, `perda_prazo_zero_iff`, `perda_total_sem_cbs` | Com o art. 379 não há perda em nenhum cenário. Sobra `kTeste V` (1% de `V`) na leitura "bruto" com compensação e em qualquer leitura com dispensa. No regime de caixa o crédito "bruto" é ganho sem PIS/COFINS pago (≥ 3,65% de `V`). Sem débito de CBS em 60 meses, o crédito se perde por inteiro |
| Estoque de abertura, art. 381 (14) | `presumido_cum_nacional`, `presumido_cum_paridade`, `excedente_fornecedor_cumulativo`, `sem_credito_fora_do_par1`, `sem_credito_zero_ou_isento`, `simples_migrado_sem_credito`, `nao_regular_sem_credito`, `perde_credito_apos_junho`, `residuo12_lt`, `residuo12_zero_iff`, `usoPerde_le`, `usoPerde_integral`, `retencao_cortar_apos_uso_total`, `retencao_cortar_zero_se_cabe` | Cumulativo recebe 9,25% do custo (paridade exata com o não cumulativo, mas R$ 560,00 acima do ônus embutido quando o fornecedor era cumulativo). Optante do Simples que migra não é coberto literalmente pelo inciso I. Apropriação após junho/2027: 0. Resíduo das 12 parcelas < 12 centavos. O texto não diz se a parcela não usada acumula (em 12 meses com CBS zero em 6: R$ 462,48 × R$ 924,96). Devolução de bem do estoque: só o Decreto, art. 611, prevê estorno; na política "cortar", depois do uso total o estorno inteiro fica retido |
| Saldo, parcelados, comprador (8) | `saldo_sem_exportacao_so_cbs`, `saldo_exportacao_todos`, `remanescente48_le`, `remanescente48_zero_apos_48`, `imobilizado_cumulativo_sem_transicao`, `exposicao_comprador_nc`, `exposicao_comprador_cum`, `exposicao_comprador_positiva` | Saldo credor só vai a ressarcimento ou outros tributos se vinculado à exportação (art. 378, IV). Imobilizado de cumulativo: sem presumido e sem parcelado (R$ 4.440,00 de remanescente que o par não cumulativo mantém num bem de R$ 48.000). Comprador não cumulativo que devolve compra de 2026 retém 9,25%: **sem dispositivo no corpus** |
| Dependência (2) | `arts_378_a_383_vigoram_antes_de_2027`, `dependencia_adct135_fecha` | A dependência do ADCT art. 135 **fecha** via arts. 378, IV e 380, § 2º. `Transicao.dependencias` ainda imprime FALHA; restam as duas do ADCT 134 |

**Ambiguidades.** "Que tenham incidido" (pago × bruto) muda o resultado entre 0 e +1% de `V`; o inciso I do art. 3º, § 2º da Lei 9.718 fala em vendas "canceladas", não "devolvidas". **Recomendação revista:** definir "incidido" como valor efetivamente pago e limitar o estorno de teste ao caixa recolhido; dispor sobre o regime de caixa (art. 408, § 3º); dizer se a parcela do art. 381, § 4º, acumula; cobrir o Simples que migra; prever estorno do comprador não cumulativo.

### Teorema 2: ordem do art. 53 × crédito presumido (arts. 168, 171)

| Teorema | Enunciado |
|---|---|
| `t2_ressarcimento_sem_lastro` | Com `cp ≤ d` e estorno `e ≤ cp`: `capRess cf cp d − capRess cf (cp−e) d = min e (capRess cf cp d)` |
| `t2_sem_lastro_positivo` | Se `e > 0` e o ressarcimento do período 1 é positivo, o ressarcimento sem lastro é positivo |
| `t2_limite_pos_estorno_le` | O limite apurado depois do estorno nunca excede o do período 1 |
| `t2_usado_ibs`, `t2_usado_cbs` | No cenário do bem usado (art. 171), o ressarcimento sem lastro é `(V·5000/10000)·1770/10000` (IBS) e `…·880/10000` (CBS), para todo `V` |
| `t2_usado_ibs_positivo` | Positivo para `V ≥ 12` |
| `t2_instancia_99999` | R$ 999,99: R$ 132,48 sem lastro (IBS 88,49 + CBS 43,99) |

**Leitura.** O presumido dedutível (sem ressarcimento) absorve o débito e libera o crédito financeiro. O estorno posterior do presumido remove o lastro do ressarcimento já pago.

**Recomendação.** Fixar na lei ou no regulamento que o ressarcimento é apurado **depois** de lançados os estornos do período, ou que o estorno posterior reabre a apuração (débito do valor ressarcido). Confirmado: a Seção X (art. 39) não traz essa regra (ver seção 4-A).

### Teorema 3: estorno presumido 2032 → 2033 (art. 168, § 4º; art. 170, § 2º)

| Teorema | Enunciado |
|---|---|
| `t3_residuos_valores` | Resíduos: apropriado = `V·520/10000`; estorno proporcional = o mesmo; estorno recalculado a 2033 = `V·1300/10000` |
| `t3_recalculado_excede` | Para todo `V`, estorno recalculado ≥ crédito apropriado, e o excesso é `V·1300/10000 − V·520/10000` |
| `t3_recalculado_excede_estrito` | Excesso ≥ 1 centavo para `V ≥ 13` |
| `t3_instancia_99999` | R$ 999,99: apropriado R$ 51,99; estorno recalculado R$ 129,99 |
| `t3_rural_excede` | Produtor rural (IBS 3,00% → 5,00%, valor líquido): excesso para `V ≥ 60` |
| `t3_queda_estorno_menor` | Se o percentual caísse, o estorno recalculado ficaria abaixo do apropriado (sentido inverso) |
| `t3_mulBps_estrito` | Lema geral: percentual maior com `V·(q−p) ≥ 10000` gera pelo menos 1 centavo a mais |

**Leitura.** Estornar pelo percentual vigente na devolução, e não pelo percentual da apropriação, estorna mais do que foi apropriado quando o percentual sobe, e menos quando desce.

**Recomendação.** Dizer expressamente que o estorno do crédito presumido é proporcional ao crédito efetivamente apropriado, pelo percentual da data da aquisição.

### Teorema 4: split payment × saldo credor e devolução (S1 e S6; Decreto 12.955, art. 35, III; LC 214, art. 53, § 2º)

| Teorema | Enunciado |
|---|---|
| `t4_retencao_com_saldo_credor` | Para `V > 0`, `n ≥ 1` parcelas todas liquidadas antes do fechamento (`k ≥ n`): retido = `D`, compensado = 0, saldo a pagar = 0, saldo credor final = `S` (intacto) |
| `t4_caixa_preso` | Com `S ≥ D`: caixa do fornecedor = `D`; caixa de referência (só compensação) = 0; restituição imediata prevista = 0 |
| `t4_devolucao_excesso` | Após devolução de `dBps ≤ 10000`, o retido acima do débito remanescente é exatamente `D·dBps/10000` |
| `t4_devolucao_excesso_positivo` | Positivo se `D·dBps ≥ 10000` |

`D = V·2650/10000`. As provas cobrem qualquer número de parcelas, com a última absorvendo o resto, e usam lemas próprios (`soma_distribuir_fecha`, `retem_sequencia`) sobre as funções do `SplitPayment`.

**Premissa normativa explícita.** `restituicaoImediataPrestador` devolve 0 por definição. Ela reproduz o texto do Decreto 12.955, art. 35, III (o prestador de pagamento não devolve valor recolhido a maior). Não é derivada da aritmética, e o teorema vale enquanto essa regra valer. O art. 53, § 2º veda correção monetária, então o crédito preso perde valor real.

**Leitura.** O fornecedor com saldo credor `S ≥ D` entrega `D` em caixa no split e continua com `S`. Em devolução posterior, o excedente retido não tem via de volta no texto do corpus.

**Recomendação.** (a) Permitir ao fornecedor com saldo credor suficiente informar a compensação antes da liquidação, para reduzir a retenção (art. 32, § 3º); (b) prever devolução automática, em prazo certo, do retido acima do débito remanescente após devolução ou cancelamento (alterar a redação do art. 35, III do Decreto); (c) permitir ressarcimento imediato (sem os prazos do art. 39, § 3º) do saldo credor retido no split, ou compensação prévia.

### Teorema 5: truncamento em parcelas (S5; Decreto 12.955, art. 26, § 4º, II)

| Teorema | Enunciado |
|---|---|
| `t5_residuo` | Se `N > 0` e `N ∤ D`: `0 < D − N·(D/N) < N` |
| `t5_sem_residuo` | Se `N ∣ D`, o resíduo é 0 |
| `t5_residuo_modelo` | No modelo (`distribuir` sem fechar o resto), o resíduo de `N` parcelas iguais é o mesmo, entre 0 e `N` |
| `t5_fecha_resto` | Com a última parcela absorvendo o resto, a soma é exatamente `D`: resíduo 0 |
| `t5_credito_zera` | Com extinção booleana (art. 47, caput), qualquer resíduo `0 < r < N` zera o crédito do adquirente, embora o Fisco tenha retido `D − r` |

A hipótese `N > 0` é necessária: com `N = 0` a divisão inteira do Lean devolve 0 e o enunciado é falso. O resíduo medido na Etapa 2 (até 9 centavos para `N ≤ 12`) é consistente com `r < N`.

**Recomendação.** Fixar na LC 214, art. 34, II (hoje silente sobre arredondamento) a regra de que a última parcela absorve a diferença, e tornar a extinção do art. 47 proporcional ao valor recolhido ou tolerar um resíduo inferior a um centavo por parcela. O Decreto 12.955, art. 26, § 4º, II (valor integral ao adquirente) já mitiga o efeito. Falta alinhar a lei à regra do decreto.

---

## 4-A. Verificação dos arts. 499–541 e da Seção X contra os Teoremas 1, 2 e 4

**Arts. 499–541 (43 artigos, 324 nós).** Todos são cláusulas de alteração de outras leis (FAT, LC 87, LC 116, Leis 9.430, 9.718, 10.637, 10.833, 11.033, LC 123, entre outras) ou revogações pontuais (art. 540, art. 541). Nenhum trata de: devolução em 2027 de venda de 2026, restituição do PIS/COFINS, estorno de crédito presumido, compensação ou transição de saldo credor de PIS/COFINS/ICMS, nem retenção do split. Pontos conferidos:

| Dispositivo | Conteúdo | Efeito nos teoremas |
|---|---|---|
| Arts. 507, 509, 537–539 | Leis 10.637, 10.833 e 9.718 (avaliação a mercado, retenção de CSLL, etanol) | Nenhum. Não há ultratividade do PIS/COFINS depois de 1º/1/2027 |
| Art. 511 | Lei 11.033 (Reporto, suspensão de IPI e II) | Nenhum |
| Art. 517 (LC 123) | Simples Nacional: opção pelo regime regular (art. 13, §§ 9º–11), crédito do adquirente (art. 23, § 1º-A), split (art. 21, § 3º-A), limites e anexos | Não cria saldo credor nem devolução. O art. 21, § 14-A restringe a restituição de IBS/CBS pago indevido (operação sem crédito ao adquirente e art. 166 do CTN), o que reforça o Teorema 4 (S6) para o optante |
| Arts. 501, 503, 508, 535, 536 | ICMS e ISS 2029–2032, CBS e Lei 9.432, LRF, veto | Confirmam o achado A5 (art. 544 os joga no inciso VI): o texto de cada um tem vigência própria |

**Veredito dos arts. 499–541: a omissão foi confirmada. Teoremas 1, 2 e 4 inalterados.**

**Seção X (art. 39 e 40, "Do Ressarcimento").** As demais "Seção X" do corpus (insumos agropecuários, seguros, disposições finais) não tratam de ressarcimento. O art. 53, § 1º remete o ressarcimento à Seção X. O art. 39 dá prazos (30, 60 ou 180 dias, § 3º), pagamento em 15 dias se o Fisco se omitir (§ 4º), fiscalização de até 360 dias (§§ 5º–7º), fiscalização posterior dos créditos ressarcidos (§ 8º) e Selic em dois casos (§ 9º: pagamento a partir do 1º dia do 2º mês seguinte ao do pedido; § 11: prazo descumprido). Formalizado em `TeoremasBrechas.lean`, seção `Ressarcimento`:

| Teorema | Brecha | Condição |
|---|---|---|
| `t2_art39_fecha_se_estorno_antes` | T2 **desaparece** | Estorno do presumido apurado antes do pagamento do ressarcimento: sem lastro = 0 |
| `t2_art39_persiste_se_estorno_depois`, `t2_art39_persiste_positivo` | T2 **persiste** | Estorno depois do pagamento: sem lastro = `min e (capRess cf cp d)`, positivo se `e > 0` e há ressarcimento. O § 8º preserva a fiscalização, mas nenhum dispositivo manda reabrir a apuração |
| `t4_art39_neutraliza_nominal`, `t4_com_art39` | T4 (S1) **atenuada** | Com `S ≥ D` e ressarcimento integral pedido e pago, o caixa líquido (`S − D`) iguala o da compensação. Persiste o custo de prazo (até 45, 75 ou 195 dias, `prazo_max_valores`) |
| `correcao_selic_iff`, `sem_correcao_ate_mes_seguinte` | T4 | Há Selic só se `mesPagamento ≥ mesPedido + 2`; pagamento no mês do pedido ou no seguinte volta nominal |

**Correção ao texto do Teorema 4.** A frase "o art. 53, § 2º veda correção, então o crédito preso perde valor real" estava incompleta: o próprio § 2º ressalva os juros de ressarcimento "expressamente previstos", que são os do art. 39, §§ 9º e 11. O crédito preso perde valor real só no saldo não solicitado (art. 39, § 1º) e na janela anterior à correção. A premissa `restituicaoImediataPrestador = 0` continua valendo: o ressarcimento é via do Fisco, não do prestador de pagamento.

**Veredito da Seção X: não fecha T2 nem T4; atenua T4 (S1) sob ressarcimento integral, e fixa as condições em que T2 desaparece.** Para o S6, ver a seção 4-B.

---

## 4-B. Arts. 29, 36 e 45 e o S6

Lidos: `lcp214_arts_29_36_45.txt` e `dec12955_saldo_recuperar_refs.txt`.

| Dispositivo | Regra | Efeito no S6 |
|---|---|---|
| LC 214, art. 45, caput e § 3º | Saldo = débitos − créditos (± ajustes); deduzem-se os valores extintos pelo art. 27, III a V (III é o split). Positivo: saldo a recolher; negativo: saldo a recuperar, para ressarcimento ou compensação | O excedente retido acima do débito remanescente é valor extinto a maior e vira **saldo a recuperar** |
| LC 214, art. 45, II | O saldo a recuperar não usado soma-se aos créditos do período seguinte | O excedente não se perde por passar de período |
| LC 214, art. 29, § 1º (LC 227/2026) | Devolve em 3 dias úteis o pagamento a maior, até o montante dos débitos extintos por split depois do fim do período | **Não alcança** o S6 (retenção dentro do período) |
| LC 214, art. 36, § 3º, II | Devolve em 3 dias úteis o excedente recolhido pelo adquirente | Via do adquirente (art. 27, IV), sem relação com o split |
| Decreto 12.955, art. 39, caput e §§ 4º a 7º | Pedido de ressarcimento até o último dia útil do mês seguinte; sem manifestação, compensa o período seguinte desde o 1º dia | Define a via de recuperação |
| Decreto 12.955, art. 465 | O saldo a recuperar remanescente em 31/12/2026 é desconsiderado e não é ressarcido | **Perda total** do excedente de S6 que sobrar nessa data |

Formalizado em `TeoremasBrechas.lean` (seção `S6 sob os arts. 29, 36 e 45`):

| Teorema | Enunciado |
|---|---|
| `s6_campos`, `s6_saldo_final` | Com retenção integral e devolução `dBps ≤ 10000`, o saldo final do art. 45, § 3º, é `outros − excesso` |
| `s6_excesso_recuperado` | Com `outros ≥ 0`: parte absorvida no próprio saldo a recolher + saldo a recuperar = excedente inteiro. Sem perda nominal |
| `s6_saldo_a_recuperar` | Sem outras operações, o excedente é integralmente saldo a recuperar |
| `s6_aproveitamento` | O saldo é aproveitável, salvo se remanescer em 31/12/2026 (art. 465), quando o aproveitamento é 0 |
| `art29p1_nao_alcanca_s6` | Sem débito extinto depois do período, o art. 29, § 1º, devolve 0 |
| `s6_custo_residual` | Ressarcimento em até 195 dias; sem Selic se pago no mês seguinte ao do pedido |

**Veredito jurídico-matemático do S6.** A brecha de perda nominal **fecha**: o excedente é saldo a recuperar (art. 45, § 3º, II), recuperável por abatimento no próprio saldo a recolher, por compensação automática ou por ressarcimento. Não é restituição imediata nem automática: o art. 29, § 1º, e o art. 36, § 3º, II, não o cobrem. Sobra custo de prazo (compensação no período seguinte ou ressarcimento em até 45, 75 ou 195 dias) e custo financeiro sem correção na compensação (art. 53, § 2º) e na janela anterior à Selic do art. 39. Duas condições mantêm a perda: (i) saldo remanescente em 31/12/2026 (Decreto, art. 465, para a CBS; a regra equivalente do IBS depende do regulamento do Comitê Gestor, fora do corpus); (ii) optante do Simples Nacional, que não apura pelo art. 45 e fica sujeito ao art. 21, § 14-A da LC 123. O Teorema 4 (S1 e S6) passa de "perda nominal sem via de volta" a "custo de prazo e de correção". A recomendação 4(b) fica como melhoria de prazo, não de correção de perda.

---

## 4-C. Os cinco regimes específicos

Módulos sem teoremas-brecha dedicados: os teoremas provam invariantes (piso, teto, conservação); as assimetrias vêm das buscas `#eval`. Valores ilustrativos conforme a seção 1 (Limites).

| Regime | Dispositivos | Cenários | Teoremas | Provado (resumo) |
|---|---|---|---|---|
| `BensImoveis` | LC 214 arts. 251–270; Dec. 359–386, 461–463 | 2.432 | 16 | Base ≤ valor; redutores nunca excedem o valor; crédito ≤ tributo; RET sem crédito; permuta com não contribuinte (leitura literal) conserva o ganho latente; sem dedução e regular × regular geram dupla tributação |
| `Combustiveis` | arts. 172–180; Dec. 259–268, 471–479 | 4.880 | 13 | Incidência única (`qtd × aliq` uma vez na cadeia); revenda sem crédito; crédito ≤ incidência; Simples unificado sem crédito; EAC tributado uma só vez na mistura; banda de 40%–90% respeitada na tabela (ilustrativa) |
| `PlanosSaude` | arts. 234–243; Dec. 330–346 | 552 | 8 | Base piso zero ≤ receitas; o passo do carregamento conserva `b − c`; crédito zero se a despesa foi deduzida; crédito do plano empresarial ≤ débito da operadora |
| `ZFM_ALC` | arts. 438–470; Dec. 432–556 | 110.952 | 18 | Presumido de IBS ≤ saldo e ≤ débito; ALC sem presumido de IBS na saída; com 100% o presumido de entrada é ineficaz; presumido sem ressarcimento e só compensável com o mesmo tributo; 6% de CBS excede o débito com redução de 60% |
| `ServicosFinanceiros` | arts. 181–233 (LC 227/2026) | 12.458 | 6 | Alíquota e tributo monótonos; sem compensação a base nunca é negativa; tarifa bancária no regime geral; Simples e previdência (art. 226) sem crédito |

**Principais assimetrias e omissões.**

- **Bens imóveis.** Redutores excedem o valor em 158 de 756 alienações (social não usado em 120, parcial em 38); ajuste > valor é extinto (adquirente não contribuinte, 174) ou infla o do adquirente regular (174; até R$ 1.490.000,00). Permuta: literal e proporcional conservam em 115 de 115; sem dedução, 32 com dupla tributação (até R$ 90.000,00); entre regulares com torna (§ 5º omisso), 45 de 115. Distrato: a revenda paga mais que a venda original em 146 de 360 (até R$ 46.375,00) porque a lei é omissa sobre restaurar ajuste e redutor social; o estorno proporcional diverge do recálculo em 174. Parcelas com juros: o rateio pelo valor pago excede o teto em 384 de 648. PF com ≤ 3 imóveis e receita > R$ 288.000 é contribuinte no ano e não no seguinte (leitura literal do art. 251, § 2º, II). Redução de 70% da locação: leituras substitutiva e cumulativa diferem em 398 bps. Rotas: a permuta de terreno e a venda direta têm carga líquida pior que a incorporação em 180 de 180; o RET é pior em 106 e melhor em 74 (ponto de equilíbrio de insumos de 13% a 37%).
- **Combustíveis.** Em compra única com revenda mista, o critério da NF diverge do consumo físico em 1.584 de 3.888 (até R$ 162.000,00); NF com alíquota acima da incidência é cortada pelo teto do Decreto, art. 267, § 4º (96 de 128 pares); entre exercícios, 810 de 864 divergem (até R$ 250.000,00). A alíquota nunca cai na tabela ilustrativa (96 altas, 0 quedas).
- **Planos de saúde.** Base negativa em 78 de 120 séries (244 meses). O piso zero sobretributa frente ao carregamento em 35 (até R$ 900,00); o carregamento (Dec. art. 333, sem atualização) deixa saldo não recuperado em 58; dedução bruta sem computar a coparticipação altera a base em 80. Glosas: nenhum tratamento é exato para as duas origens (o retroativo é exato só para despesa deduzida; o estorno de crédito só para despesa creditada).
- **ZFM/ALC.** Em toda exportação (13.824 por tributo) os presumidos geram receita líquida negativa (pode ser estímulo deliberado, mas sem teto); na devolução, 6.464 (IBS) e 11.520 (CBS), e o novo presumido sobre bem devolvido e revendido aparece em 13.824 (IBS) e 27.648 (CBS). Saldo travado (só compensável, sem débito): 9.216 (IBS) e 6.912 (CBS). Estorno do art. 444, § 4º, recalculado ≠ apropriado em 160 de 360; o do art. 445, § 4º, em 172; o do art. 447, § 2º, é invariante. O prazo de internamento cruza o exercício nos meses 10–12 (120 dias) e 7–12 (210). O adquirente comercial credita 112% (Sul/Sudeste) a 146% (demais) do IBS nominal. O art. 450 não tem cláusula de estorno por devolução.
- **Serviços financeiros.** O art. 192 não carrega base negativa: sem compensação paga-se mais em 2.464 de 7.000, e o saldo carregado fica sem uso em 4.148. **Revisão (23/12/2026):** o `LCP214:art.301` permite deduzir a base negativa "nos regimes específicos de serviços financeiros, planos de assistência à saúde e concursos de prognósticos" das bases positivas dos 5 anos seguintes (também `DEC12955:art.278`). A premissa de que o art. 192 não carrega base negativa contraria esse texto, e os números que dependem dela (2.464 e 4.148 de 7.000) ficam suspensos até a revisão jurídica. Crédito do tomador > tributo do banco em 358 (alocado) e 972 (destaque nominal); banco recolhe zero e tomador credita em 996. Devolução: se a restituição não é dedutível (lacuna no art. 192), o prestador fica com resíduo em 54 de 135 (até R$ 114,99). Seguro: crédito nominal > tributo em 408 (até R$ 62,50); dedução indevida de sinistro de contribuinte em 156.

## 4-D. ICMS e ISS na transição 2029–2032 (`IcmsIss.lean`)

Dispositivos: ADCT, arts. 128, 129 e 134; LC 87, arts. 20, § 5º, e 31-A (incluído pelo art. 501 da LC 214); LC 116, arts. 8º, 8º-A e 8º-B (incluído pelo art. 508); DL 406, art. 9º, §§ 1º e 3º; CF, art. 155, § 2º, IV, VI e VII. São 21 teoremas, todos universais (salvo uma instância numérica), e 3 buscas.

| Ponto | Teoremas | Resultado no modelo |
|---|---|---|
| Cronograma | `cronograma_coincide`, `leituras_mesma_base`, `leituras_iguais_multiplo_10` | Os percentuais da LC (10% a 40%) e os décimos do ADCT (9/10 a 6/10) coincidem; com a mesma base as leituras diferem no máximo 1 bps, e nada para alíquotas múltiplas de 0,1 p.p. |
| Base da redução | `base_congelada_diverge` | A LC reduz a alíquota "vigente em 31 de dezembro de 2028"; o ADCT, a "fixada na legislação". Uma alteração de 0,1 p.p. ou mais depois de 2028 faz as leituras divergirem |
| Piso do ISS | `iss_no_piso_fica_abaixo`, `iss_abaixo_piso_limiares`, `iss_no_piso_adct`, `piso_preservado_anula_reducao` | O Município com 2% em 2028 cai a 1,8%, 1,6%, 1,4% e 1,2%; ficam abaixo de 2% as alíquotas de 2028 menores que 2,22% (2029), 2,49% (2030), 2,85% (2031) e 3,32% (2032). Se o piso prevalecer, o Município no piso não tem redução |
| Benefícios | `rb_neutra_proporcional`, `rb_dupla_sobretributa`, `cp_reduzido_proporcional`, `cp_nao_reduzido_subtributa` | Redução de base mantida é proporcional; reduzi-la também (sem o § 4º do art. 31-A) sobretributa. Crédito presumido sobre o valor da operação reduzido é proporcional; mantido, subtributa |
| Interna × interestadual | `reducao_monotona`, `interna_nao_inferior_preservada`, `difal_proporcional` | A redução preserva o art. 155, § 2º, VI; o diferencial do inciso VII cai na mesma proporção (±1 bps) |
| ISS fixo | `fixo_literal_excesso`, `fixo_literal_2032` | Se as "alíquotas fixas" do DL 406 não forem reduzidas, a sociedade profissional paga, por profissional, o percentual de redução do ano a mais (40% em 2032) |
| CIAP | `nominal_ge_continuacao`, `nominal_gt_continuacao`, `nominal_eq_ultimo_fator_integral`, `apropriado_perde_remanescente` | Três leituras do "saldo [...] pelo prazo remanescente" do ADCT, art. 134, § 3º, I: nominal (sem o fator de saídas tributadas), com o último fator de 2032, ou só o já apropriado. A nominal nunca dá menos que a continuação do regime do ICMS e dá mais quando há saídas não tributadas; a restritiva perde exatamente as frações remanescentes |

Buscas: em 8.804 pares (ano, alíquota de 1% a 23%), nenhuma inversão entre interna e interestadual; 7.480 diferenças de 1 bps entre as leituras, todas em alíquotas não múltiplas de 10 bps; 688 casos de ISS abaixo do piso na faixa de 1% a 5%.

O grafo de remissões (`docs/matriz_icms_iss_transicao.md`) não encontrou remissão sem destino entre a transição e as leis de ICMS/ISS; os itens sem destino nessas leis são revogações antigas (LC 116, art. 10 → DL 406; DL 406, art. 13 → CTN).

Duas das três "dependências de vigência com FALHA" do achado A4 (ADCT 134, § 2º, e § 3º, I) apontavam para a LC 87, que não estava no corpus. Com a LC 87 no registro, a remissão do § 3º, I, resolve para `LC87:art.20:par.5`; o conteúdo dela é tratado nos teoremas de CIAP acima.

---

## 5. Recomendações consolidadas

| # | Norma | Ajuste proposto | Teorema |
|---|---|---|---|
| 1 | Regulamento de IBS/CBS e LC 214, arts. 542–544 (os arts. 499–541 não contêm a regra) | Regra expressa para devolução ocorrida em jan/2027 de venda de dez/2026: restituição do PIS/COFINS pago; estorno de IBS/CBS limitado ao caixa recolhido | T1 |
| 2 | LC 214, art. 53 e art. 39 (Seção X) | Acrescentar ao art. 39 que o ressarcimento é apurado depois dos estornos do período, ou que o estorno posterior reabre a apuração (débito do valor ressarcido) | T2 |
| 3 | LC 214, arts. 168, § 4º; 170, § 2º; 171, § 1º | Estorno do presumido proporcional ao crédito apropriado, pelo percentual da aquisição | T3 |
| 4 | Decreto 12.955, art. 35, III; LC 214, arts. 32, § 3º e 53 | Compensação prévia à retenção, ou devolução automática e tempestiva do retido acima do débito remanescente | T4 |
| 5 | LC 214, art. 34, II; Decreto 12.955, art. 26, § 4º, II | Última parcela absorve o resto; extinção proporcional em vez de booleana | T5 |
| 7 | LC 214, arts. 379 e 381; Dec. 12.955, art. 611 | "Incidido" = pago; regime de caixa; acumulação das parcelas; Simples que migra; estorno do estoque | T1 revisto |
| 8 | LC 214, arts. 257–262; 444–450 | Restaurar ajuste e redutor social no distrato; torna entre regulares; estorno por devolução no art. 450 (o carregamento no art. 192 saiu da lista: o art. 301 já o prevê) | Seção 4-C |
| 6 | Registro do Planalto (CTN, LC 214, Decreto 12.955) | Corrigir os 101 IDs, remissões e parênteses da Etapa 1 e incluir no registro os artigos ausentes do CTN (104, 112, 133, 144, 162, 164, 173, 187 e outros) | Etapa 1 |

## 6. Achados sem prova nesta etapa

A3 (efeito cruzado da política `vigente` nas viradas 2028→29 a 2031→32), A4 (dependências de vigência: a do ADCT 135 fecha via arts. 378, IV e 380, § 2º; restam 2 FALHA no ADCT 134), A5 (art. 544: arts. 501, 503, 508, 535 e 536 caem no inciso VI), A6 (saldo credor preso na virada), A7 (compensação 2026 com retenção simultânea), A8 (presumido sem guarda de vigência em 2026), S2 (momento da liquidação), S3 (ordem simplificado × compensação) e S4 (sub e sobre-retenção do simplificado). Todos dependem de decisão normativa; os arts. 499–541 e a Seção X foram lidos e não os resolvem (A4 e A5 confirmados, ver seção 4-A). Próximo passo sugerido: formalizar a extinção parcial no `NaoCumulatividade` (hoje booleana) e provar a ordem de imputação entre o art. 33, § 3º, II e o art. 53, II.
