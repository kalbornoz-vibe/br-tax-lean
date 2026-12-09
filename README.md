# br-tax-lean

**Auditoria formal neuro-simbólica da Reforma Tributária do consumo (LC 214/2025 e normas conexas): texto legal → AST → modelos executáveis e teoremas em Lean 4.**

![Lean](https://img.shields.io/badge/Lean-v4.16.0-blue)
![Teoremas](https://img.shields.io/badge/Teoremas-205%20provados%20(0%20sorry)-brightgreen)
![Cenários](https://img.shields.io/badge/Cen%C3%A1rios-~240.000%20simulados-orange)
![Base](https://img.shields.io/badge/Base-LC%20214%2F2025%20%26%20Dec.%2012.955%2F2026-lightgrey)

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
 │ 13.367 nós com ID    │   │ cas (5.646 candida-  │   │ (centavos e bps);        │
 │ estável              │   │ tos) + classificação │   │ busca exaustiva (#eval); │
 │ LEI:art.N:par.N:...  │   │ por Haiku →          │   │ teoremas para todo V     │
 │                      │   │ 101 defeitos         │   │ (omega, simp, indução)   │
 └──────────────────────┘   └──────────────────────┘   └──────────────────────────┘
        scripts/01           scripts/02, 03, 03b          lean/BrTaxChecks/
        scripts/04–11 (extração por tema)
```

1. **Ingestão / AST (Python).** O HTML consolidado é parseado em dispositivos com ID estável; scripts temáticos extraem os trechos a modelar.
2. **Triagem / modelagem (LLM).** Regras determinísticas apontam numeração duplicada, remissões quebradas e parênteses desbalanceados; o LLM classifica os candidatos e propõe o dispositivo de destino. Os resultados alimentam a modelagem.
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

---

## 3. Principais resultados e descobertas

### Etapa 1: auditoria formal

Foram **101 defeitos** de redação e de registro (CTN 40, LC 214 40, Decreto 12.955 21), em 13.367 nós:

| Classe | Qtde |
|---|---:|
| ID duplicado, mesmo ID de destino (colisão ou nó repetido) | 40 |
| ID duplicado por perda do sufixo `-A`, `-B` etc. (dispositivos de LC 227/2026 e Decretos 13.075 e 13.194/2026) | 40 |
| Dispositivo atribuído ao artigo errado (ex.: `CTN:art.161:par.1-3` é o art. 162) | 16 |
| Remissão quebrada (`LCP214:art.517`: § 17-A do art. 18 e §§ 9º a 15 do art. 3º) | 1 |
| Parêntese desbalanceado ou nota truncada (`DEC12955:art.239`, `396`, `420`, `468`) | 4 |

O ID duplicado quebra qualquer remissão por ID, e artigos do CTN ausentes do registro (104, 112, 133, 144, 162, 164, 173, 187, entre outros) ficam fora de qualquer verificação automática.

### Etapas 2 e 3: simulação e provas universais

| Módulo `.lean` | Cenários | Teoremas | Principais achados |
|---|---:|---:|---|
| `Certificates` | n/a | 0 | Certificados de verificação usados pelos demais módulos |
| `NaoCumulatividade` | 30.456 | 9 | 0 crédito acima do destaque ou do tributo; 120 anulações legítimas (art. 51); 156 cenários em que a ordem de estorno altera o resultado |
| `CreditoPresumido` | 55.296 | 19 | Ressarcimento sem lastro em 4.352 (T2); estorno recalculado ≠ apropriado em ≈ 5,8 mil (T3) |
| `Transicao` | ≈ 1.000 | 7 | Perda em 88 de 96 casos na virada 2026→27 (política `original`); 3 dependências de vigência com falha (A4) |
| `TransicaoPisCofins` | ≈ 70 | 34 | **Teorema 1 revisto pelo art. 379**: sem ele, perda em 8 de 12 casos; com ele, ganho 9, neutro 3, perda 0 |
| `SplitPayment` | 22.025 | 6 | Caixa preso com saldo credor em 1.024 (T4); resíduo de truncamento em parcelas (T5) |
| `BensImoveis` | 2.432 | 16 | Redutores excedem o valor em 158 de 756; dupla tributação em permutas e distratos |
| `Combustiveis` | 4.880 | 13 | Critério NF × consumo físico diverge em 1.584 de 3.888 |
| `PlanosSaude` | 552 | 8 | Base negativa em 78 de 120 séries; nenhum tratamento de glosa é exato para as duas origens |
| `ZFM_ALC` | 110.952 | 18 | Receita líquida negativa em todas as exportações; estorno recalculado ≠ apropriado em 160 de 360 |
| `ServicosFinanceiros` | 12.458 | 6 | Art. 192 sem carregamento de base negativa; crédito do tomador > tributo do banco em 358 |
| `TeoremasBrechas` | n/a | 69 | Teoremas T1 a T5, Seção X (art. 39) e fechamento do S6 |
| **Total** | **≈ 240.000** | **205** | 199 enunciados distintos (6 teoremas `t1r_*` reexportam `TransicaoPisCofins`); 0 `sorry` |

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

O detalhamento completo está em [`relatorio_final_lexifina_br.md`](relatorio_final_lexifina_br.md).

---

## 4. Estrutura do repositório

```text
br-tax-lean/
├── README.md
├── relatorio_final_lexifina_br.md      # relatório consolidado das 3 etapas
├── .gitignore
├── docs/
│   ├── relatorio_stage1.md             # Etapa 1: defeitos formais
│   └── relatorio_stage2.md             # Etapa 2: simulações e assimetrias
├── scripts/
│   ├── 01_parse_planalto.py            # baixa o HTML e gera a AST/registro
│   ├── 02_prefilter.py                 # pré-filtro determinístico de candidatos
│   ├── 03_pro_triage.py                # triagem dos candidatos via Claude CLI
│   ├── 03b_gerar_relatorio_stage1.py   # gera docs/relatorio_stage1.md
│   ├── 04_extrair_arts_47_56.py        # não cumulatividade
│   ├── 05_extrair_split_payment.py
│   ├── 06_extrair_credito_presumido.py
│   ├── 07_extrair_transicao_vigencia.py
│   ├── 08_extrair_lacunas_corpus.py
│   ├── 09_extrair_arts_29_36_45.py
│   ├── 10_extrair_regimes_especificos.py
│   └── 11_extrair_pis_cofins_transicao.py
├── data/
│   ├── raw_html/                       # HTML do Planalto (gitignored; gerado pelo script 01)
│   │   └── cf88, ctn, dec12955, ec132, lcp214, lei9718, lei10637, lei10833 (.html)
│   └── ast_json/
│       ├── all_nodes.json              # 13.367 nós
│       ├── candidates.json
│       ├── suspicious_candidates.json
│       ├── triage_progress.json
│       ├── registry.txt
│       ├── adct_transicao_tributaria.txt
│       ├── lcp214_arts_47_56.txt
│       ├── lcp214_arts_168_171.txt
│       ├── lcp214_arts_29_36_45.txt
│       ├── lcp214_arts_499_541.txt
│       ├── lcp214_credito_presumido.txt
│       ├── lcp214_secao_x.txt
│       ├── lcp214_split_payment.txt
│       ├── lcp214_transicao_vigencia.txt
│       ├── dec12955_credito_presumido_refs.txt
│       ├── dec12955_saldo_recuperar_refs.txt
│       ├── dec12955_split_payment_refs.txt
│       ├── pis_cofins_core.txt
│       ├── transicao_pis_cofins_refs.txt
│       └── regimes/
│           ├── bens_imoveis.txt
│           ├── combustiveis.txt
│           ├── planos_saude.txt
│           ├── servicos_financeiros.txt
│           └── zfm_alc.txt
└── lean/
    ├── lakefile.toml
    ├── lake-manifest.json
    ├── lean-toolchain                  # leanprover/lean4:v4.16.0
    ├── BrTaxChecks.lean
    └── BrTaxChecks/
        ├── Certificates.lean
        ├── NaoCumulatividade.lean
        ├── CreditoPresumido.lean
        ├── Transicao.lean
        ├── TransicaoPisCofins.lean
        ├── SplitPayment.lean
        ├── BensImoveis.lean
        ├── Combustiveis.lean
        ├── PlanosSaude.lean
        ├── ZFM_ALC.lean
        ├── ServicosFinanceiros.lean
        └── TeoremasBrechas.lean
```

---

## 5. Como reproduzir localmente

### Lean 4 (verificação formal)

```bash
# 1. Instalar o elan (gerenciador de toolchains do Lean)
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh
#    Windows (PowerShell): veja as instruções em https://github.com/leanprover/elan

# 2. Compilar os 12 módulos (o elan baixa o Lean v4.16.0 conforme lean/lean-toolchain)
cd lean
lake build
```

A compilação termina com saída 0. Não há dependência de Mathlib.

### Scripts Python (extração)

Execute sempre a partir da raiz do repositório (os caminhos são relativos).

```bash
pip install requests beautifulsoup4

python scripts/01_parse_planalto.py              # baixa o HTML e gera data/ast_json/all_nodes.json
python scripts/02_prefilter.py                   # candidatos a defeito
python scripts/03_pro_triage.py                  # triagem via Claude CLI (requer `claude` no PATH)
python scripts/03b_gerar_relatorio_stage1.py     # docs/relatorio_stage1.md

python scripts/04_extrair_arts_47_56.py          # extrações temáticas (04 a 11)
python scripts/05_extrair_split_payment.py
python scripts/06_extrair_credito_presumido.py
python scripts/07_extrair_transicao_vigencia.py
python scripts/08_extrair_lacunas_corpus.py
python scripts/09_extrair_arts_29_36_45.py
python scripts/10_extrair_regimes_especificos.py
python scripts/11_extrair_pis_cofins_transicao.py
```

A etapa 03 usa o [Claude Code CLI](https://claude.com/claude-code) (`npm install -g @anthropic-ai/claude-code`); as demais dependem apenas de acesso ao Planalto e de `data/raw_html/`.

---

## 6. Aviso metodológico

Este repositório tem caráter **técnico-acadêmico e de auditoria formal**. Não constitui parecer jurídico nem orientação tributária.

- Os teoremas valem **para o modelo**; que o modelo reproduza a lei é premissa dos módulos, e a conferência dos artigos citados contra o texto legal não foi refeita.
- As alíquotas de referência (CBS 8,80%, IBS 17,70%, PIS/COFINS 9,25%, ICMS/ISS 17,70%) são **ilustrativas**.
- A aritmética é inteira (centavos e basis points) e **trunca**; conclusões estritas (`> 0`) exigem um piso de `V`.
- Há premissas fora do corpus (alíquota de PIS/COFINS-Importação, fração de PIS/COFINS no DAS, alíquotas *ad rem* de combustíveis, regra do IBS no saldo de 31/12/2026, entre outras), listadas na seção 1 do relatório final.
- Resultados deliberados ou de arredondamento (vedação de ressarcimento, anulação do art. 51, neutralidade da transição) não geram recomendação.

**Relatórios:**

- [`relatorio_final_lexifina_br.md`](relatorio_final_lexifina_br.md): consolidado das 3 etapas
- [`docs/relatorio_stage1.md`](docs/relatorio_stage1.md): Etapa 1, defeitos formais
- [`docs/relatorio_stage2.md`](docs/relatorio_stage2.md): Etapa 2, simulações e assimetrias
