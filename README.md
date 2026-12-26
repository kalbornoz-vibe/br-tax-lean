# br-tax-lean

**Auditoria formal neuro-simbólica da legislação tributária federal, a partir da Reforma do consumo (LC 214/2025): texto legal → AST → modelos executáveis e teoremas em Lean 4.**

![Lean](https://img.shields.io/badge/Lean-v4.16.0-blue)
![Teoremas](https://img.shields.io/badge/Teoremas-315%20provados%20(0%20sorry)-brightgreen)
![Cenários](https://img.shields.io/badge/Cen%C3%A1rios-~249.000%20simulados-orange)
![Base](https://img.shields.io/badge/Base-763%20normas%20federais-lightgrey)

> **Origem do projeto.** Este trabalho é inspirado no projeto da **Lexifina** de verificação formal de legislação em Lean 4 ([`lexifina/global-law`](https://github.com/lexifina/global-law), licença CC0 1.0), operacionalizado com base em IA (extração, triagem e modelagem assistidas por LLM). Nenhum arquivo do repositório da Lexifina foi reutilizado: scripts, modelos e provas foram reconstruídos de forma independente.

---

## Sumário

1. [Visão geral e arquitetura](#1-visão-geral-e-arquitetura)
2. [Escopo normativo auditado](#2-escopo-normativo-auditado)
3. [Principais resultados](#3-principais-resultados-e-descobertas)
4. [Estrutura do repositório](#4-estrutura-do-repositório)
5. [Como reproduzir localmente](#5-como-reproduzir-localmente)
6. [Aviso metodológico](#6-aviso-metodológico)

---

## 1. Visão geral e arquitetura

O projeto trata a legislação como código: o texto consolidado do Planalto vira um registro de dispositivos com ID estável, um LLM triageia os defeitos, e os dispositivos de maior risco são formalizados em Lean 4, onde uma busca exaustiva encontra assimetrias e provas universais as generalizam para todo valor `V`.

```text
 ┌──────────────────────┐   ┌──────────────────────┐   ┌──────────────────────────┐
 │ 1. INGESTÃO / AST    │   │ 2. TRIAGEM / MODELO  │   │ 3. KERNEL LEAN 4         │
 │    (Python)          │──▶│    (LLM)             │──▶│    (verificação formal)  │
 │                      │   │                      │   │                          │
 │ HTML do Planalto →   │   │ Regras determinísti- │   │ Funções sobre inteiros   │
 │ 155.582 nós com ID   │   │ cas (6.259 candida-  │   │ (centavos e bps);        │
 │ estável e vigência   │   │ tos) + classificação │   │ busca exaustiva (#eval); │
 │ LEI:art.N:par.N:...  │   │ por Haiku → 1 achado │   │ teoremas para todo V     │
 │                      │   │ e 32 artefatos       │   │ (omega, simp, indução)   │
 └──────────────────────┘   └──────────────────────┘   └──────────────────────────┘
        scripts/01, 12, 13   scripts/02, 03, 03b          lean/BrTaxChecks/
        scripts/04–11, 14 (extração por tema)   scripts/15 (rastreabilidade)
```

1. **Ingestão / AST (Python).** O HTML consolidado é parseado em dispositivos com ID estável (`scripts/planalto_parser.py`); redações anteriores ficam como `superseded` e revogados/vetados com status próprio. `12_vigencia.py` data o início e o fim de efeitos dos dispositivos alterados ou revogados pela LC 214 (arts. 542 a 544) e `13_grafo_remissoes.py` resolve as remissões explícitas entre normas. Scripts temáticos extraem os trechos a modelar.
2. **Triagem / modelagem (LLM).** Regras determinísticas apontam numeração duplicada, remissões quebradas e parênteses desbalanceados; o LLM classifica cada candidato como defeito do texto, artefato da extração ou sem defeito, e propõe o dispositivo de destino. Os resultados alimentam a modelagem.
3. **Kernel Lean 4.** Os dispositivos viram funções puras; a Etapa 2 varre cenários por `#eval` e a Etapa 3 prova as assimetrias reais como teoremas, sem `sorry` e sem Mathlib.

---

## 2. Escopo normativo auditado

| # | Diploma | Uso no projeto |
|---|---|---|
| 1 | Constituição Federal de 1988 (CF/88) | Fundamento constitucional da reforma |
| 2 | ADCT | Transição tributária (arts. 125–135) |
| 3 | Código Tributário Nacional (CTN) | Auditoria formal de numeração e remissões (Etapa 1) |
| 4 | Emenda Constitucional 132/2023 | Cronograma da transição |
| 5 | Lei Complementar 214/2025 (com a LC 227/2026) | Núcleo da auditoria e dos modelos Lean |
| 6 | Decreto 12.955/2026 | Regulamento da CBS (split payment, saldo, ressarcimento) |
| 7 | Lei 9.718/1998 | PIS/COFINS cumulativo (transição) |
| 8 | Leis 10.637/2002 e 10.833/2003 | PIS/COFINS não cumulativo (transição) |
| 9 | Lei Complementar 87/1996 (Kandir) | ICMS: crédito, CIAP, saldo credor e redução de 2029–2032 (art. 31-A) |
| 10 | Lei Complementar 116/2003 | ISS: alíquotas mínima e máxima e redução de 2029–2032 (art. 8º-B) |
| 11 | Lei Complementar 160/2017 | Convalidação de benefícios de ICMS (cruzada com o ADCT, art. 128) |
| 12 | Lei Complementar 24/1975 | Convênios do ICMS (revogada em 2033 pelo art. 543) |
| 13 | Decreto-Lei 406/1968 | ISS fixo das sociedades profissionais (art. 9º) |
| 14 | Lei Complementar 192/2022 | ICMS monofásico de combustíveis |
| 15 | Decreto-Lei 4.657/1942 (LINDB) | Conflito entre normas, lacuna, sucessão no tempo e interpretação |
| 16 | Decreto 9.830/2019 | Regulamento da LINDB: motivação das decisões |

Todos os snapshots têm URL, SHA-256 e data em [`data/raw_manifest.json`](data/raw_manifest.json). São de 08/12/2026 as normas 3 a 8, de 23/12/2026 as normas 9 a 14 e de 26/12/2026 as normas 15 e 16. A Constituição, com o ADCT, e as demais normas são de 25/12/2026, já com a EC 143/2026.

**Expansão federal.** O registro passou a 763 normas (155.582 dispositivos, 135.517 ativos): a Constituição inteira, leis complementares, leis, decretos-leis, medidas provisórias e decretos regulamentadores de matéria tributária federal. Critério, lista e exclusões em [`docs/corpus.md`](docs/corpus.md). Não é a totalidade da legislação: ver também [`docs/defeitos_registro.md`](docs/defeitos_registro.md).

---

## 3. Principais resultados e descobertas

### Etapa 1: auditoria formal

A primeira versão deste repositório listava 101 "defeitos" de redação e de registro. A revisão do parser mostrou que eram, quase todos, **artefatos da extração**: HTML malformado no CTN (`<b><p></b>`) apagava os cabeçalhos dos arts. 104, 112, 133, 144, 162, 164, 173 e 187; a regex não capturava o sufixo depois do ordinal (`Art. 7º-A`); e a CF/88 inteira estava rotulada como ADCT. Com o parser corrigido, 94 dos 96 achados de numeração duplicada desaparecem, e os IDs ativos duplicados caem de 291 para 14. O caso entra no artigo como limite de validade: a verificação formal não protege contra erro na extração, e o LLM racionalizou os artefatos como defeitos da lei.

Refeita sobre as 14 primeiras normas (16.866 nós, 6.259 candidatos, 87 após o pré-filtro; as demais entraram depois e não foram triadas), a triagem atribui **1 achado ao texto legal** e 32 a artefatos de extração:

| Achado | Dispositivo | Situação |
|---|---|---|
| Remissão a dispositivo vetado | `LC87:art.20:par.4` remete à "forma do art. 28"; `LC87:art.28` é "(VETADO)" | Conferido no registro; relevância jurídica a avaliar |

Detalhes em [`docs/relatorio_stage1.md`](docs/relatorio_stage1.md); os testes de regressão do parser estão em `tests/test_parser.py`.

### Etapas 2 e 3: simulação e provas universais

| Módulo `.lean` | Cenários | Teoremas | Principais achados |
|---|---:|---:|---|
| `Certificates` | n/a | 0 | Tabela gerada (ID, status, hash do texto) dos dispositivos citados nos modelos; conferida por `tests/test_rastreabilidade.py` |
| `NaoCumulatividade` | 30.456 | 9 | 0 crédito acima do destaque ou do tributo; 120 anulações legítimas (art. 51); 156 cenários em que a ordem de estorno altera o resultado |
| `CreditoPresumido` | 55.296 | 19 | Ressarcimento sem lastro em 4.352 (T2); estorno recalculado ≠ apropriado em ≈ 5,8 mil (T3) |
| `Transicao` | ≈ 1.000 | 7 | Perda em 88 de 96 casos na virada 2026→27 (política `original`); 3 dependências de vigência com falha (A4) |
| `TransicaoPisCofins` | ≈ 70 | 34 | **Teorema 1 revisto pelo art. 379**: sem ele, perda em 8 de 12 casos; com ele, ganho 9, neutro 3, perda 0 |
| `SplitPayment` | 22.025 | 6 | Caixa preso com saldo credor em 1.024 (T4); resíduo de truncamento em parcelas (T5) |
| `BensImoveis` | 2.432 | 16 | Redutores excedem o valor em 158 de 756; dupla tributação em permutas e distratos |
| `Combustiveis` | 4.880 | 13 | Critério NF × consumo físico diverge em 1.584 de 3.888 |
| `PlanosSaude` | 552 | 8 | Base negativa em 78 de 120 séries; nenhum tratamento de glosa é exato para as duas origens |
| `ZFM_ALC` | 110.952 | 18 | Receita líquida negativa em todas as exportações; estorno recalculado ≠ apropriado em 160 de 360 |
| `ServicosFinanceiros` | 12.458 | 6 | Crédito do tomador > tributo do banco em 358. O achado "art. 192 sem carregamento de base negativa" está suspenso: o art. 301 prevê o carregamento |
| `TeoremasBrechas` | n/a | 69 | Teoremas T1 a T5, Seção X (art. 39) e fechamento do S6 |
| `IcmsIss` | 8.804 | 21 | ISS no piso de 2% em 2028 cai abaixo do piso em 2029–2032; base congelada em 2028 (LC) × base corrente (ADCT); dupla redução de benefícios sobretributa; CIAP × ADCT 134 em três leituras |
| `Lindb` | n/a | 21 | Critérios da LINDB e do CTN para conflito, lacuna, tempo e interpretação; decreto incompatível com a lei perde em qualquer leitura |
| `ModeloDecisao` | n/a | 27 | Regras, princípios e postulados em um caminho dos fatos à decisão; margem de escolha; auditoria de decisões |
| `Aduaneiro` | n/a | 3 | II, IE e tributos na importação: remessas postais, bagagem, base do Imposto de Exportação |
| `Cide` | n/a | 3 | CIDE-Digital, CIDE-Tecnologia, CIDE-Combustíveis, taxa da CVM e TCFA |
| `Csll` | n/a | 7 | Alíquotas por setor, compensação da base negativa e Adicional da CSLL de 15% |
| `ImpostoSeletivo` | n/a | 3 | Alíquotas de veículos, bebidas alcoólicas e bens minerais |
| `Iof` | n/a | 7 | Crédito de principal definido, VGBL e títulos |
| `Ipi` | n/a | 2 | Valor tributável entre interdependentes, créditos e alíquota a partir de 2027 |
| `Irpf` | n/a | 4 | Tabelas, redução do imposto, tributação mínima, ganho de capital e atividade rural |
| `Irpj` | n/a | 3 | Alíquota e adicional, prejuízos, lucro presumido com a LC 224 e ágio |
| `Itr` | n/a | 1 | Tabela de alíquotas, grau de utilização e valor da terra nua tributável |
| `NormasGerais` | n/a | 0 | Decadência, multa de mora, teto da multa de ofício e anterioridade (só funções) |
| `PisCofins` | n/a | 1 | Regime geral de 2026: cumulativo, não cumulativo e importação |
| `Previdenciario` | n/a | 6 | Segurado, servidor, contribuinte individual, RAT, CPRB e Municípios |
| `SimplesNacional` | n/a | 1 | Tabelas do Simples até 2028, fator r e limites do MEI |
| **Total** | **≈ 249.000** | **315** | 309 enunciados distintos (6 teoremas `t1r_*` reexportam `TransicaoPisCofins`); 0 `sorry`; nenhum axioma fora de `propext`, `Quot.sound` e `Classical.choice` (`scripts/check_axioms.py`) |

**Os cinco teoremas de brecha** (`TeoremasBrechas.lean`):

| Teorema | Tema | Resultado |
|---|---|---|
| T1 | Virada dez/2026 → jan/2027 (EC 132, art. 2º, § 4º; LC 214, arts. 542–544) | Em R$ 10.000,00, perda de R$ 825,00 a R$ 925,00 sem regra expressa. **Revisto pelo art. 379**: com ele não há perda em nenhum cenário; sobra ganho de até 1% de `V` conforme a leitura de "incidido" (bruto × pago) |
| T2 | Ordem do art. 53 × crédito presumido (arts. 168 e 171) | Estorno posterior do presumido remove o lastro do ressarcimento já pago; o art. 39 fecha a brecha só se o estorno vier antes |
| T3 | Estorno do presumido 2032 → 2033 (arts. 168, § 4º e 170, § 2º) | Estornar pelo percentual vigente excede o crédito apropriado quando o percentual sobe |
| T4 | Split payment × saldo credor e devolução (Dec. art. 35, III; LC 214, art. 53, § 2º) | Caixa preso com `S ≥ D`; retido acima do débito remanescente em devoluções |
| T5 | Truncamento em parcelas (Dec. art. 26, § 4º, II) | Resíduo `0 < r < N` zera o crédito do adquirente com extinção booleana |

**Fechamento do S6 (arts. 29, 36 e 45).** A leitura dos arts. 29, 36 e 45 da LC 214 e dos dispositivos correlatos do Decreto 12.955 fechou a análise do corpus. O excedente retido acima do débito remanescente é **saldo a recuperar** (art. 45, § 3º, II), recuperável por abatimento, compensação ou ressarcimento; a perda nominal deixa de existir e sobra **custo de prazo e de correção**. O art. 29, § 1º, e o art. 36, § 3º, II, não cobrem o caso. A perda persiste apenas (i) com saldo remanescente em 31/12/2026 (Decreto, art. 465) e (ii) para optante do Simples Nacional (LC 123, art. 21, § 14-A).

**Os cinco regimes específicos** (módulos sem teoremas-brecha dedicados; provam invariantes de piso, teto e conservação):

| Regime | Dispositivos | Destaque |
|---|---|---|
| `BensImoveis` | LC 214, arts. 251–270 | Distrato: a revenda paga mais que a venda original em 146 de 360 |
| `Combustiveis` | LC 214, arts. 172–180 | Entre exercícios, 810 de 864 divergem |
| `PlanosSaude` | LC 214, arts. 234–243 | Piso zero sobretributa em 35 séries |
| `ZFM_ALC` | LC 214, arts. 438–470 | O art. 450 não tem cláusula de estorno por devolução |
| `ServicosFinanceiros` | LC 214, arts. 181–233 | Saldo carregado sem uso em 4.148 de 7.000 |

**ICMS e ISS na transição** (`IcmsIss.lean`; LC 87, art. 31-A; LC 116, arts. 8º-A e 8º-B; ADCT, arts. 128, 129 e 134; DL 406, art. 9º):

| Ponto | Resultado no modelo |
|---|---|
| Cronograma | Os percentuais da LC (10% a 40%) e os décimos do ADCT (9/10 a 6/10) são o mesmo cronograma; com a mesma base, diferem no máximo 1 bps de arredondamento |
| Base da redução | A LC reduz a alíquota "vigente em 31 de dezembro de 2028"; o ADCT, a "fixada na legislação". Se o ente elevar a alíquota em 0,1 p.p. ou mais depois de 2028, as leituras divergem |
| Piso do ISS | O Município com 2% em 2028 fica abaixo do piso do art. 8º-A em todos os anos; em 2032, toda alíquota abaixo de 3,32% cai abaixo de 2% |
| Benefícios | Reduzir também o percentual de uma redução de base (ignorar o art. 31-A, § 4º) sobretributa; não reduzir um crédito presumido fixo subtributa |
| Interna × interestadual | A redução proporcional preserva a regra do art. 155, § 2º, VI, da CF; o diferencial cai na mesma proporção (±1 bps) |
| ISS fixo | Se as "alíquotas fixas" do DL 406 não forem reduzidas, a sociedade profissional paga 40% a mais em 2032 que na leitura proporcional |
| CIAP | O "saldo pelo prazo remanescente" (ADCT, art. 134, § 3º, I) tem três leituras; a nominal nunca dá menos que a continuação do regime do ICMS |

**LINDB e modelo de decisão** (`Lindb.lean` e `ModeloDecisao.lean`): o julgador informa fatos, conceitos abertos e pesos, e o resultado é calculado. O modelo mostra quais pontos decidem e exige motivo para cada um. Explicação sem Lean em [`docs/modelo_decisao.md`](docs/modelo_decisao.md).

**Módulos por tributo federal** (41 teoremas em 13 módulos, de `Aduaneiro` a `SimplesNacional`): funções que calculam o tributo conforme o texto legal e propriedades básicas delas, como faixas contínuas, tetos e limites. Os comentários citam os dispositivos aplicados pelo ID do registro.

As fichas de revisão jurídica dos teoremas serão publicadas depois da revisão. O cruzamento das remissões entre a transição e as leis de ICMS/ISS está em [`docs/matriz_icms_iss_transicao.md`](docs/matriz_icms_iss_transicao.md), e a auditoria das subtrações em `Nat`, em [`docs/auditoria_nat.md`](docs/auditoria_nat.md).

O detalhamento completo está em [`relatorio_final_lexifina_br.md`](relatorio_final_lexifina_br.md).

---

## 4. Estrutura do repositório

```text
br-tax-lean/
├── README.md
├── relatorio_final_lexifina_br.md      # relatório consolidado das 3 etapas
├── requirements.txt
├── .github/workflows/ci.yml            # lake build + axiomas + pytest
├── docs/
│   ├── relatorio_stage1.md             # Etapa 1: defeitos formais (refeita)
│   ├── relatorio_stage2.md             # Etapa 2: simulações e assimetrias
│   ├── auditoria_nat.md                # subtrações truncadas em Nat nos modelos
│   ├── matriz_icms_iss_transicao.md    # remissões transição × ICMS/ISS
│   ├── modelo_decisao.md               # regras, princípios e postulados em um modelo de decisão
│   ├── corpus.md                       # critério, normas incluídas e o que ficou de fora
│   └── defeitos_registro.md            # limites conhecidos da extração e da fonte
├── scripts/
│   ├── planalto_parser.py              # download, manifesto e parser (compartilhado)
│   ├── 00_descobrir_corpus.py          # índice dos quadros oficiais do Planalto
│   ├── 00b_baixar_corpus.py            # baixa as normas de data/corpus/selecao.txt
│   ├── 01_parse_planalto.py            # gera o registro (data/ast_json/nodes/)
│   ├── 02_prefilter.py                 # pré-filtro determinístico de candidatos
│   ├── 03_pro_triage.py                # triagem dos candidatos via Claude CLI
│   ├── 03b_gerar_relatorio_stage1.py   # gera docs/relatorio_stage1.md
│   ├── 04 a 11, 14_*.py                # extrações temáticas (14: ICMS/ISS)
│   ├── 12_vigencia.py                  # início e fim de efeitos (LC 214, arts. 542 a 544)
│   ├── 13_grafo_remissoes.py           # remissões explícitas entre normas
│   ├── 15_rastreabilidade.py           # IDs citados → hash do texto; gera Certificates.lean
│   ├── 16 a 18, 21_*.py                # qualidade, vigência, docs/corpus.md e normas ausentes
│   ├── consulta.py                     # consulta por dispositivo, texto, remissão ou norma
│   └── check_axioms.py                 # sorry e axiomas
├── tests/                              # regressão do parser e rastreabilidade (pytest)
├── data/
│   ├── raw_manifest.json               # URL, SHA-256 e data de cada snapshot
│   ├── raw_html/                       # HTML do Planalto (gitignored)
│   ├── corpus/                         # seleção, ementas, qualidade, vigência e normas ausentes
│   └── ast_json/
│       ├── nodes/<NORMA>.json          # 155.582 nós em 763 arquivos (active, superseded, revoked, vetoed)
│       ├── vigencia.json, remissoes.json, rastreabilidade.json
│       ├── candidates.json, suspicious_candidates.json, triage_progress.json, registry.txt (Etapa 1, 14 normas)
│       ├── *.txt                       # extrações temáticas da LC 214, do Decreto e do ADCT
│       ├── regimes/                    # bens imóveis, combustíveis, planos de saúde, serviços financeiros, ZFM/ALC
│       └── icms_iss/                   # LC 87, LC 116, LC 160, LC 24, DL 406, LC 192 e transição
└── lean/
    ├── lakefile.toml, lake-manifest.json
    ├── lean-toolchain                  # leanprover/lean4:v4.16.0
    ├── AxiomCheck.lean                 # fora da biblioteca; usado por check_axioms.py
    ├── BrTaxChecks.lean
    └── BrTaxChecks/
        ├── Certificates.lean           # gerado por 15_rastreabilidade.py
        ├── NaoCumulatividade.lean, CreditoPresumido.lean, SplitPayment.lean
        ├── Transicao.lean, TransicaoPisCofins.lean, TeoremasBrechas.lean
        ├── BensImoveis.lean, Combustiveis.lean, PlanosSaude.lean
        ├── ZFM_ALC.lean, ServicosFinanceiros.lean
        ├── IcmsIss.lean                # ICMS e ISS em 2029–2032
        ├── Lindb.lean, ModeloDecisao.lean
        ├── Irpf.lean, Irpj.lean, Csll.lean, PisCofins.lean, Previdenciario.lean, SimplesNacional.lean
        ├── Ipi.lean, ImpostoSeletivo.lean, Iof.lean, Aduaneiro.lean, Itr.lean, Cide.lean
        └── NormasGerais.lean
```

---

## 5. Como reproduzir localmente

### Lean 4 (verificação formal)

```bash
# 1. Instalar o elan (gerenciador de toolchains do Lean)
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh
#    Windows (PowerShell): veja as instruções em https://github.com/leanprover/elan

# 2. Compilar os 28 módulos (o elan baixa o Lean v4.16.0 conforme lean/lean-toolchain)
cd lean
lake build

# 3. Conferir que nenhum teorema usa sorry, native_decide ou axioma fora do núcleo
python ../scripts/check_axioms.py
```

A compilação termina com saída 0. Não há dependência de Mathlib.

### Scripts Python (extração)

Execute sempre a partir da raiz do repositório (os caminhos são relativos).

```bash
pip install -r requirements.txt

python scripts/01_parse_planalto.py              # usa os snapshots de data/raw_html/ (confere o SHA-256 do manifesto)
python scripts/01_parse_planalto.py --refresh    # baixa de novo do Planalto e atualiza data/raw_manifest.json
python scripts/01_parse_planalto.py --candidatos # refaz candidates.json, agora com o registro inteiro
python scripts/02_prefilter.py                   # candidatos a defeito
python scripts/03_pro_triage.py                  # triagem via Claude CLI (requer `claude` no PATH)
python scripts/03b_gerar_relatorio_stage1.py     # docs/relatorio_stage1.md

python scripts/04_extrair_arts_47_56.py          # extrações temáticas (04 a 11 e 14)
python scripts/05_extrair_split_payment.py
python scripts/06_extrair_credito_presumido.py
python scripts/07_extrair_transicao_vigencia.py
python scripts/08_extrair_lacunas_corpus.py
python scripts/09_extrair_arts_29_36_45.py
python scripts/10_extrair_regimes_especificos.py
python scripts/11_extrair_pis_cofins_transicao.py
python scripts/14_extrair_icms_iss.py

python scripts/12_vigencia.py                    # data/ast_json/vigencia.json
python scripts/13_grafo_remissoes.py             # remissoes.json e docs/matriz_icms_iss_transicao.md
python scripts/15_rastreabilidade.py             # rastreabilidade.json e lean/BrTaxChecks/Certificates.lean

python scripts/00_descobrir_corpus.py            # índice dos quadros oficiais (não versionado, 20 MB)
python scripts/00b_baixar_corpus.py              # normas de data/corpus/selecao.txt que faltam no manifesto
python scripts/16_qualidade_corpus.py            # data/corpus/qualidade.json
python scripts/17_vigencia_normas.py             # data/corpus/vigencia_normas.json
python scripts/21_normas_ausentes.py             # data/corpus/normas_ausentes.json
python scripts/18_relatorio_corpus.py            # docs/corpus.md

python scripts/consulta.py id LEI9249:art.10     # consulta ao registro (ver --help)

python -m pytest tests -q                        # regressão do parser e rastreabilidade
```

O `data/raw_html/` não é versionado. Sem ele, `--refresh` baixa a versão atual do Planalto, que pode diferir dos snapshots usados (o manifesto registra o hash esperado). A etapa 03 usa o [Claude Code CLI](https://claude.com/claude-code) (`npm install -g @anthropic-ai/claude-code`). O CI (`.github/workflows/ci.yml`) roda `lake build`, a checagem de axiomas e os testes.

---

## 6. Aviso metodológico

Este repositório tem caráter **técnico-acadêmico e de auditoria formal**. Não constitui parecer jurídico nem orientação tributária.

- Os teoremas valem **para o modelo**; que o modelo reproduza a lei é o objeto da revisão jurídica, em andamento.
- As alíquotas de referência (CBS 8,80%, IBS 17,70%, PIS/COFINS 9,25%, ICMS/ISS 17,70%) são **ilustrativas**. O ICMS e o ISS são modelados só pelas normas gerais federais; leis estaduais e municipais e convênios do Confaz estão fora do corpus.
- A aritmética é inteira (centavos e basis points) e **trunca**; conclusões estritas (`> 0`) exigem um piso de `V`.
- Há premissas fora do corpus (alíquota de PIS/COFINS-Importação, fração de PIS/COFINS no DAS, alíquotas *ad rem* de combustíveis, regra do IBS no saldo de 31/12/2026, entre outras), listadas na seção 1 do relatório final.
- Resultados deliberados ou de arredondamento (vedação de ressarcimento, anulação do art. 51, neutralidade da transição) não geram recomendação.

**Relatórios:**

- [`relatorio_final_lexifina_br.md`](relatorio_final_lexifina_br.md): consolidado das 3 etapas
- [`docs/relatorio_stage1.md`](docs/relatorio_stage1.md): Etapa 1, defeitos formais (refeita com o parser corrigido)
- [`docs/relatorio_stage2.md`](docs/relatorio_stage2.md): Etapa 2, simulações e assimetrias
- [`docs/corpus.md`](docs/corpus.md): normas do registro, critério e exclusões
- [`docs/matriz_icms_iss_transicao.md`](docs/matriz_icms_iss_transicao.md): remissões entre a transição e as leis de ICMS/ISS
- [`docs/auditoria_nat.md`](docs/auditoria_nat.md): subtrações truncadas em `Nat` nos modelos
