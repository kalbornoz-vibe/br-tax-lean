# Auditoria de subtração truncada em `Nat` (lean/BrTaxChecks)

Escopo: leitura estática dos 12 arquivos `lean/BrTaxChecks/*.lean`. Contei cada **subtração `Nat`** em corpo de `def` (inclusive as `def busca*` que alimentam `#eval`, e uma `#eval` com `s!`), excluindo comentários, enunciados/provas de teoremas e subtrações que o elaborador resolve em `Int`. Verifiquei com `lean` num arquivo de teste que `((a : Nat) - (b : Nat) : Int)` e `(a : Int) + b - c - (b - a)` elaboram em **`Int`** (os `Nat` entram só como folhas), enquanto `((S - D : Nat) : Int)` subtrai em `Nat`.

Unidade de contagem: um "sítio" = uma expressão `x - y` (ou encadeada `x - y - z`, contada uma vez) em um ponto do código; `capRess` conta 2 (subtração externa e interna), `absDif` conta 2 (dois ramos).

Legenda: **OK-int** = OK-intencional; **OK-imp** = OK-impossível (b ≤ a por construção, por `min`, por guarda `if`, ou por teorema); **RISCO**. O símbolo **†** marca OK-imp *condicional*: vale por pré-condição de domínio (ex.: `bps ≤ 10000`, `torna ≤ valor`) que o tipo não impõe, mas que teoremas/buscas assumem; está contado em OK-imp, não em RISCO (para não superestimar risco).

## 1. Resumo

| módulo | nº ocorrências | OK-intencional | OK-impossível (dos quais †) | RISCO |
|---|---:|---:|---:|---:|
| BensImoveis | 19 | 1 | 18 (4†) | 0 |
| Combustiveis | 2 | 0 | 2 (2†) | 0 |
| CreditoPresumido | 25 | 4 | 21 | 0 |
| NaoCumulatividade | 14 | 0 | 14 (6†) | 0 |
| PlanosSaude | 7 | 0 | 7 (3†) | 0 |
| ServicosFinanceiros | 10 | 0 | 10 (1†) | 0 |
| SplitPayment | 33 | 1 | 32 (2†) | 0 |
| TeoremasBrechas | 5 | 1 | 1 | **3** (latentes) |
| Transicao | 12 | 2 | 10 (5†) | 0 |
| TransicaoPisCofins | 8 | 2 | 6 | 0 |
| ZFM_ALC | 9 | 1 | 8 (3†) | 0 |
| Certificates | 0 | 0 | 0 | 0 |
| **Total** | **144** | **12** | **129 (26†)** | **3** |

### Itens RISCO (todos em `TeoremasBrechas.lean`, todos latentes: nenhum teorema/`#eval` atual os exercita fora do domínio seguro)
1. **L389 `ressarcimentoPago`**, `cp - e`: se o estorno `e` > presumido apropriado `cp`, o excesso de estorno some.
2. **L393 `semLastro`**, o `cp - e` dentro de `capRess cf (cp - e) d`: mesma quantidade, mesmo risco.
3. **L418 `caixaLiquidoReferencia`**, `S - D` em `Nat` dentro de cast para `Int`: com `D > S` a referência dá 0 em vez de `-(D - S)` (caixa a pagar).

## 2. Detalhe por módulo

Formato: `linha | def | expressão | quantidade | classe`.

### 2.1 BensImoveis.lean

| linha | def | expressão | quantidade / justificativa | classe |
|---|---|---|---|---|
| 56 | `baseAposAjuste` | `valor - dedAjuste valor ajuste` | base após redutor de ajuste; `dedAjuste = min ajuste valor ≤ valor` | OK-imp |
| 63 | `baseAlienacao` | `baseAposAjuste … - dedSocial a` | base final; `dedSocial = min _ baseAposAjuste` (provado: `base_le_valor`, `base_mais_deducoes`) | OK-imp |
| 138 | `baseLocMes` | `aluguelMes - min aluguelMes (socialLocMes l)` | base mensal da locação, após redutor social | OK-imp |
| 191 | `resolverPermutaNC` | `t - ded` | base da torna recebida; `ded = min _ t ≤ t` nos dois ramos | OK-imp |
| 192 | `resolverPermutaNC` | `p.ajusteDado - ded` | ajuste restante; comentário na L190: "ajuste menos a torna, sem ficar negativo" (§ 5º-A, alínea c) | OK-int |
| 193 | `resolverPermutaNC` | `p.valorDado - t` | valor do imóvel recebido (torna paga pelo NC `t`); `t > valorDado` seria valor negativo, sem sentido econômico. Os teoremas `permuta_nc_literal_conserva` e `permuta_nc_sem_deducao_dupla` já assumem `tornaPagaNC ≤ valorDado` | OK-imp † |
| 199 | `resolverPermutaRegReg` | `valorDado + tornaPagaRegular - tornaPagaNC` | idem (valor recebido não negativo). `permuta_regreg_torna_dupla` assume `tornaPagaNC = 0` | OK-imp † |
| 236 | `tributoRetido` | `a.valor - a.valor * devolvidoBps / 10000` | valor retido após devolução; exige `devolvidoBps ≤ 10000` (as buscas usam ≤ 10000) | OK-imp † |
| 241 | `parcelasPrincipais` | `v - (v / n) * (n - 1)` | última parcela absorve o resto; só avaliada com `i + 1 == n` (logo `n ≥ 1`) e `(v/n)*(n-1) ≤ v` | OK-imp |
| 244 | `baseParcela` | `pago - min ajP pago` | `min` | OK-imp |
| 245 | `baseParcela` | `b - min socP b` | `min` (teorema `baseParcela_le`) | OK-imp |
| 263 | `calcParcelas` | `pago - b` | dedução da parcela; `b ≤ pago` (`baseParcela_le`) | OK-imp |
| 388 | `buscaAlienacao` | `ajusteTransmitido a - v` | excesso de ajuste; guarda `aj > v && adq == .regular` (nesse caso `ajusteTransmitido = aj`) | OK-imp |
| 476 | `buscaParcelas` | `esperado - prin.somaDeducoes.min esperado` | perda de arredondamento | OK-imp |
| 482 | `buscaParcelas` | `pago.somaDeducoes - esperado` | guarda `>` | OK-imp |
| 512 | `buscaLocacao` | `aliqLocacao aliqRef - aliqLocacaoCumulativa aliqRef` | 531 - 265 (aliqRef = 1770): positivo; a 2ª é `⌊x*5000/10000⌋*3000/10000 ≤ x*3000/10000` | OK-imp |
| 554 | `buscaDistrato` | `reve - orig` | guarda `reve > orig` | OK-imp |
| 561 | `buscaDistrato` | `tributoAlienacao a - tributoRetido a f` | tributo exato do estorno; `tributoRetido` usa valor menor e a base é monótona em `valor` (não provado no Lean) | OK-imp |
| 598 | `rotaPermuta` | `n - np` | unidades vendidas = construídas - dadas em permuta; `np ≤ n` (buscas: np ∈ {1,2,4}, n ∈ {10,20,40}); `np > n` daria 0 unidades tributáveis em silêncio | OK-imp † |

Int deliberado: `deltaGanho` (docstring: "se negativa, parte escapa"), `difTimingTorna`, `rotaLiquido` (com `.toNat` guardado por `>` em `buscaRotas`), `Int.natAbs ((est : Int) - exato)` em `buscaDistrato`.

### 2.2 Combustiveis.lean

| linha | def | expressão | quantidade | classe |
|---|---|---|---|---|
| 210 | `volEac` | `10000 - im` | denominador `1 - IM` (Dec. art. 265 § 1º). Com `im ≥ 10000` o denominador vira 0 e `/ 0 = 0` (EAC = 0). `mistura_a_menor_ressarce` assume `imObrig < 10000` | OK-imp † |
| 254 | `creditoAposPerdaParcial` | `creditoComb a - devolucaoProporcional (creditoComb a) qtdPerdida a.qtd` | crédito mantido na proporção do volume usado; `devolucaoProporcional ≤ crédito` só se `qtdPerdida ≤ a.qtd`. Nota: `perda_parcial_le` é provado por `omega` só pela saturação, logo não restringe `qtdPerdida` | OK-imp † |

Int deliberado: `ajusteMistura` (art. 179 II, "positivo = recolhe; negativo = ressarce"), `Int.natAbs` das diferenças nas `busca*`.

### 2.3 CreditoPresumido.lean

| linha | def | expressão | quantidade | classe |
|---|---|---|---|---|
| 72 (x2) | `absDif` | `a - b` / `b - a` | módulo da diferença, ramificado por `if a ≥ b` | OK-imp |
| 116 (x2) | `capRess` | `rr - (d - n)` (externa e interna) | limite legal do ressarcimento. Docstring: "os não ressarcíveis consomem os débitos primeiro". Saturar em 0 é o modelo: negativo seria saldo devedor, não ressarcimento (`capRess_le_naive`, `capRess_le_rr`, `capRess_eq_naive`) | OK-int |
| 170, 171 | `fluxo` | `10000 - an` | `an = anulBps ≤ 10000` (`anulBps_le`) | OK-imp |
| 172 (x2) | `fluxo` (`vaza`) | `cp - cpNet - mulBps cp an` (e idem `cf`) | vazamento de arredondamento: `⌊x(1-a)⌋ + ⌊xa⌋ ≤ x` | OK-imp |
| 180 | `fluxo` (`estornoRecalc`) | `10000 - an` | idem | OK-imp |
| 184 (x2) | `fluxo` (`retidoRecalc`) | `c.valor - mulBps c.valor dEv`; `10000 - an` | `dEv = dC + dPerda`; as duas parcelas são ≤ 10000 e mutuamente exclusivas (construtores distintos de `Evento`), logo `dEv ≤ 10000` (não imposto no tipo) | OK-imp |
| 186 | `fluxo` (`deb2`) | `deb - mulBps deb (dVenda …)` | `dVenda ≤ 10000` (`min d 10000`) | OK-imp |
| 190 | `fluxo` (`r1Naive`) | `(rrBase + nBase) - deb` | "ressarcimento se o saldo credor fosse integralmente ressarcido" (comentário de `Fluxo.r1Naive`); saldo devedor não é ressarcimento | OK-int |
| 193 | `fluxo` | `estorno - rrE` | `rrE ∈ {0, estorno}` | OK-imp |
| 194 (x2) | `fluxo` (`cap2`) | `rrBase - rrE`; `nBase - nE` | `estorno = mulBps cpNet dEv ≤ cpNet`; se ressarcível `rrE = estorno ≤ cpNet ≤ rrBase`, senão `nE = estorno ≤ cpNet = nBase` | OK-imp |
| 197, 198 | `fluxo` | `10000 - anulBps …`; `cr3Net - mulBps cr3Net (dVenda …)` | `anulBps ≤ 10000`; `dVenda ≤ 10000` | OK-imp |
| 202 | `fluxo` (`posterior`) | `r1Legal - cap2` | "ressarcido no período 1 sem lastro" (campo medido como excesso, ≥ 0 por definição). Com `devolucaoVenda`, `deb2 < deb` faz `cap2 > r1Legal`; o lastro adicional (negativo) é descartado por saturação. Como a quantidade modelada é o excesso sem lastro, é intencional, mas o "lastro extra" não aparece em nenhum campo | OK-int |
| 318 | `flagsDe.viola` | `k.cpNet + k.cfNet - k.estorno` | `estorno ≤ cpNet` (`mulBps_le`, `dEv ≤ 10000`) | OK-imp |
| 321 (x2) | `flagsDe` | `a.r1Naive - a.r1Legal` (e `b`) | `capRess_le_naive` | OK-imp |
| 326, 327 | `flagsDe` | `a.cpNet - a.estorno` (e `b`) | idem | OK-imp |
| 454 | `#eval` (s!) | `a.cpNet - a.estorno` | só texto | OK-imp |

Int deliberado: `viola` (`rev : Int`, `cred2 : Int`).

### 2.4 NaoCumulatividade.lean

| linha | def | expressão | quantidade | classe |
|---|---|---|---|---|
| 113 | `creditoApropriavel` | `10000 - anulacaoBps op` | `anulacaoBps ∈ {0, 10000, min _ 10000}`; `credito_nunca_excede_destaque_sem_presumido` | OK-imp |
| 146 | `utilizar` | `credito - a` | `a = min credito vencidos` | OK-imp |
| 147 | `utilizar` | `credito - a - b` | `b = min (credito - a) periodo` (`utilizar_conserva`) | OK-imp |
| 283 | `buscaAssimetrias` | `v - a` | `a = v / 2` | OK-imp |
| 362, 364, 365 | `avaliarCadeia` | `deb3 - devolucaoProporcional deb3 s 10000` (e `deb2`, `cr3`) | débito/crédito após devolução; ≤ só se `s ≤ 10000` (`devolucao_proporcional_le` exige `devolvido ≤ total`); `s` vem de `Dev.b2c b / b2b b`, sem clamp | OK-imp † |
| 371 | `avaliarCadeia` (`desvio`) | `v1 - cr2` | crédito presumido sobre valor líquido, `cr2 ≤ v1` (`presumidoLiquido ≤ valor`); só avaliada quando `presum > 0` | OK-imp |
| 374 | `avaliarCadeia` | `10000 - an`; `10000 - s` | `an ≤ 10000`; `s` como acima | OK-imp (`s` †) |
| 375, 378 | `avaliarCadeia` | `10000 - an` | idem | OK-imp |
| 376, 377 | `avaliarCadeia` | `cA - devolucaoProporcional cA s 10000`; `deb2 - …` | idem (`s ≤ 10000`) | OK-imp † |

Int deliberado: `saldoLiquidoEtapa2` ("debitoSaida - credito"), `net2 : Int`, `perdaOrdemA/B : Int`, `Int.natAbs` em `buscaAssimetrias` e `desvio`.

### 2.5 PlanosSaude.lean

| linha | def | expressão | quantidade | classe |
|---|---|---|---|---|
| 101 | `creditoPlanoEmpresarial` | `10000 - min repasseEmpregadoBps 10000` | `min` | OK-imp |
| 206 (x2) | `buscaSinistralidade` | `p.contraprestacoes - cp`; `p.indenizacoes - cp` | `cp = indenizacoes * cop / 10000`; na série, `contraprestacoes = prem + ind*cop/10000 ≥ cp` e `cop ≤ 2000` | OK-imp † |
| 209 | `buscaSinistralidade` | `p.contraprestacoes - p.indenizacoes * cop / 10000` | idem | OK-imp † |
| 219 | `buscaSinistralidade` | `p0 - p1` | guarda `p0 > p1` | OK-imp |
| 293, 297 | `resumoGlosa` | `ideal - real`; `real - ideal` | cada uma em ramo com guarda (`real < ideal`; `else` com `real ≠ ideal` e `¬ real < ideal`) | OK-imp |

Int deliberado (o módulo é o exemplo mais explícito de base negativa): `baseBruta : Int` ("pode ser negativa em meses de pico"), `basePisoZero` (`.toNat`, piso zero modelado), `passoCarry`/`apurarComCarry` (carregamento em Int), `(a - b).natAbs` em `buscaSinistralidade` (Int, pois `bases : List Int`).

### 2.6 ServicosFinanceiros.lean

| linha | def | expressão | quantidade | classe |
|---|---|---|---|---|
| 77 (x2) | `passo` (`.tributoOrigem`) | `carryTrib - u`; `t - u` | `u = min t carryTrib` | OK-imp |
| 144 | `creditoAdquirente` | `a.valor - a.principalSelic` | despesa financeira líquida da parcela Selic (arts. 194 e 196); `principalSelic` é parte do `valor` pago (default 0) | OK-imp † |
| 270, 278 | `buscaCompensacao` | `tt - tb`; `t0 - tt` | guardas `tb + 1 < tt`; `t0 > tt` | OK-imp |
| 353, 358 | `buscaMista` | `cred - trib` | guardas `cred > trib` | OK-imp |
| 363 | `buscaMista` | `trib - cred` | guarda `trib > cred` | OK-imp |
| 442 | `buscaSeguro` | `c - t` | guarda `c > t` | OK-imp |
| 452 | `buscaSeguro` | `honesto - t` | guarda `honesto > t` | OK-imp |

Int deliberado: `margem`, `baseSeguro`, `basePrevidencia`, `baseCapitalizacao`, `baseMista`, `efeitoProvisao`, `liquido` em `buscaDevolucao`. Os `.toNat` em `passo .nenhuma`, `tributoSeguro`, `tributoBancoMista` e na construção de `PeriodoMargem` em `buscaCompensacao` são o piso zero do texto do art. 192 ("a base não pode ser negativa"), explícito e comentado em `Compensacao.nenhuma`.

### 2.7 SplitPayment.lean

| linha | def | expressão | quantidade | classe |
|---|---|---|---|---|
| 57 | `retencaoPadrao` | `debito - extinto` | art. 32, § 3º, "diferença positiva entre o débito destacado e o já extinto" (docstring). O caso `extinto > debito` (excesso) é medido à parte em `avaliarDevolucao.excesso` | OK-int |
| 64 (x2) | `parcelas` | `n - 1`; `valor - (n - 1) * (valor / n)` | só com `n ≠ 0`; `(n-1)*⌊v/n⌋ ≤ v` | OK-imp |
| 77 | `distribuir` | `total - soma resto` | soma de pisos de `total*p/s` sobre subconjunto dos pesos ≤ total | OK-imp |
| 89 | `compensaPeriodo` | `credito - min credito outros` | `min` | OK-imp |
| 91 | `compensaPeriodo` | `disp - c` | `c = min disp debitoOp` | OK-imp |
| 126 (x2) | `avaliar` (compensação/pagamento) | `d - comp0`; `c.outros - min c.credito c.outros` | `comp0 = min disp d ≤ d`; `min` | OK-imp |
| 130, 131 | `avaliar` (`.adquirente`) | `outros - min …`; `credito - min …` | `min` | OK-imp |
| 134 | `avaliar` (`.splitPadrao`) | `d - ext1` | `ext1 ≤ d` (`retencaoPadrao_conserva`, `retem_sequencia`) | OK-imp |
| 137 (x2) | idem | `d - ext2`; `outros - min …` | `ext2 ≤ d` (ext1 + comp com `comp ≤ d - ext1`) | OK-imp |
| 143 | `avaliar` (simplificado, `splitPrimeiro`) | `total - u` | `u = min pool total` | OK-imp |
| 145 (x2) | idem | `comp - min comp (…)`; `c.outros - min c.outros u` | `min` | OK-imp |
| 147 (x3) | idem | `pool - u`; `total - u - comp`; `credito - comp` | `u ≤ pool`, `comp = min credito (total - u)` | OK-imp |
| 150 | idem (ramo `else`) | `total - comp` | `comp = min credito total` | OK-imp |
| 151 | idem | `comp - min comp c.outros` | `min` | OK-imp |
| 153 (x3) | idem | `pool - u`; `total - comp - u`; `credito - comp` | `u = min pool (total - comp)` | OK-imp |
| 162 | `caixaReferencia` | `d + c.outros - min c.credito (c.outros + d)` | `min ≤ outros + d` | OK-imp |
| 179 | `avaliarDevolucao` | `d - est` | `est = devolucaoProporcional d dBps 10000`; `est ≤ d` só com `dBps ≤ 10000`. `s6_saldo_final` e `s6_excesso_recuperado` têm `hd : dBps ≤ 10000`; `s6_campos` (igualdade pela definição) não precisa | OK-imp † |
| 180 | idem | `ext - min ext d'` | `min` (é o campo `excesso`: o negativo vira campo próprio) | OK-imp |
| 182 | idem | `v - devolucaoProporcional v dBps 10000` | idem (`dBps ≤ 10000`) | OK-imp † |
| 183 | idem | `d' - min ext d'` | `min` | OK-imp |
| 185 | idem | `d' - extFim` | `extFim ≤ d'` (começa em `min ext d' ≤ d'` e `retencaoPadrao_conserva`) | OK-imp |
| 274, 301 | `buscaSplit` | `cx - ref`; `prop - cb` | guardas `cx > ref`; `cb < prop` | OK-imp |
| 337 | `residuoPagamentoParcial` | `debitoParcela - ret` | resíduo de truncamento; `ret = Σ ⌊d·p/s⌋ ≤ d` (`sum_floor_le`) | OK-imp |

Int deliberado: `Int.natAbs ((x.creditoFinal : Int) - y.creditoFinal)` em `buscaSplit`.

### 2.8 TeoremasBrechas.lean

| linha | def | expressão | quantidade | classe |
|---|---|---|---|---|
| 389 | `ressarcimentoPago` | `cp - e` | presumido apropriado menos estorno `e` (art. 39 §§ 3º-8º). Cenário de risco: `e > cp`, por exemplo o estorno recalculado pelo percentual do ano seguinte (`t3_recalculado_excede_estrito` mostra `estornoRecalc > cpNet` em `cenResiduos` e `cenRural`). O excesso `e - cp` some em vez de reduzir crédito financeiro ou virar débito. **Afetaria**: `semLastro`; `t2_art39_fecha_se_estorno_antes` (vale trivialmente, pois os dois lados usam o mesmo `cp - e`); `t2_art39_persiste_se_estorno_depois` e `t2_art39_persiste_positivo` (já exigem `he : e ≤ cp`, `hcp : cp ≤ d`, então não cobrem o caso); `t2_limite_pos_estorno_le` (enunciada sem hipótese, mas só é verdadeira graças à saturação). Nenhum teorema/`#eval` instancia hoje `e` com `estornoRecalc` | **RISCO** (latente) |
| 393 (a) | `semLastro` | `ressarcimentoPago … - capRess cf (cp - e) d` (subtração externa) | `capRess` é monótona decrescente em `n` e `cp - e ≤ cp` (`t2_limite_pos_estorno_le`) | OK-imp |
| 393 (b) | `semLastro` | `cp - e` | idem L389 | **RISCO** (latente) |
| 418 | `caixaLiquidoReferencia` | `((S - D : Nat) : Int)` | caixa líquido de referência: compensa `D` e pede ressarcimento de `S - D` (art. 53, II). Com `D > S` o correto seria `-(D - S)` (a pagar), mas em `Nat` dá 0, e o contraste com `caixaLiquidoSplit = S - D` (Int) some. **Afetaria**: `t4_art39_neutraliza_nominal` e `t4_com_art39`, ambas com `D ≤ S` / `debitoDe V 2650 ≤ S` como hipótese (portanto corretas). Risco só se a definição for reutilizada fora dessa hipótese | **RISCO** (latente, baixo) |
| 693 | `devolucaoArt29P1` | `pago - aRecolher` | art. 29 § 1º: devolução do **pagamento a maior**; pagamento menor que o devido não gera devolução (diferença positiva) | OK-int |

Int deliberado: `caixaLiquidoSplit`, `saldoFinalArt45 : Int` ("positivo: a recolher; negativo: a recuperar"), `saldoARecolher = s.toNat`, `saldoARecuperar = (-s).toNat`.

### 2.9 Transicao.lean

| linha | def | expressão | quantidade | classe |
|---|---|---|---|---|
| 37 (x2) | `icmsDecimos` | `10 - (ano - 2028)` | só no ramo `2028 < ano ≤ 2032`, logo `ano - 2028 ∈ 1..4` | OK-imp |
| 48 | `cbsBps` | `p.cbsRefBps - 10` | CBS 2027-28 = referência - 0,1 p.p. (art. 347); exige `cbsRefBps ≥ 10` (default 880; `Params` livre) | OK-imp † |
| 54 | `ibsBps` | `10 - icmsDecimos ano` | `icmsDecimos ≤ 10` | OK-imp |
| 115 | `cargaTeste` | `10000 - reducaoBps` | exige `reducaoBps ≤ 10000` (testes: 0..10000) | OK-imp † |
| 118 | `cargaTeste` | `p.cbsRefBps - 10` | idem L48 | OK-imp † |
| 119 | `cargaTeste` | `cbsBruta - ibsCobrado` | IBS deduzido da CBS em combustíveis (art. 347 § 2º); exige `cbsRef ≥ 10` | OK-imp † |
| 279 | `caixa` (`.pisCofins`) | `debito p t anoV valor - k` | em 2026 o caixa de PIS/COFINS cai pela compensação com IBS+CBS (art. 348); `k = 1,00%` do valor vs PIS/COFINS padrão 9,25%. Se `pisCofinsBps < 100`, o excedente (que `compensar2026` trata como ressarcimento) seria perdido. Com `Params` padrão e com os perfis de `TransicaoPisCofins` (925 e 365 bps) é impossível. `kTeste_le` prova o análogo para `pcPago` | OK-imp † |
| 390 | `parcelas` | `saldo - saldo / n * n` | resto da divisão | OK-imp |
| 404 | `compensar2026` | `a.pcDebito - a.pcCredito` | PIS/COFINS devido em dez/2026 (art. 348, I); o negativo é o saldo credor, tratado em `saldoCredorPC` | OK-int |
| 406 | `compensar2026` | `a.recolhido - usado` | `usado = min recolhido devido` | OK-imp |
| 408 | `saldoCredorPC` | `a.pcCredito - a.pcDebito` | complemento da L404 (saldo credor = diferença positiva) | OK-int |

Int deliberado: `cargaTeste : Int`, `liquido : Int` ("positivo = imposto a pagar; negativo = saldo credor preso"), `somaDeltas` (perda/ganho pelo sinal de `d`), `ruidoMesmoAno`.

### 2.10 TransicaoPisCofins.lean

| linha | def | expressão | quantidade | classe |
|---|---|---|---|---|
| 76 | `pcPago` | `pcDebito s.pf s.V - kTeste s.V` | PIS/COFINS pago após compensar IBS/CBS de teste; `kTeste_le` prova `kTeste V ≤ pcDebito pf V` para os dois perfis | OK-imp (provado) |
| 167 | `perdaPrazo` | `credito - usoCbs credito debitos` | `usoCbs = min credito _` | OK-imp |
| 300 | `residuo12` | `c - 12 * (c / 12)` | resto (`residuo12_lt`) | OK-imp |
| 318 | `usoAcumula` | `disp - u` | `u = min disp d` | OK-imp |
| 355 (a) | `retencaoCortar` | `estornoEstoque c bps - min (…) (c - usadas)` (externa) | `min` | OK-imp |
| 355 (b) | `retencaoCortar` | `c - usadas` | parcelas ainda não apropriadas (docstring: "só reduz as parcelas ainda não apropriadas"); `usadas > c` dá 0 | OK-int |
| 393 | `remanescente48` | `(48 - apropriadas) * parcela48 c` | parcelas restantes de 48; zero após 48 (`remanescente48_zero_apos_48`) | OK-int |
| 537 | `#eval` (s!) | `c - 48 * parcela48 c` | só texto, resto da divisão | OK-imp |

Contagem do módulo: OK-int = {355(b), 393} = 2; OK-imp = {76, 167, 300, 318, 355(a), 537} = 6; total 8.

Int deliberado: `liquido` ("positivo: recupera mais do que pagou; negativo: perda nominal"), `excedenteSobreEmbutido`, `diferencaParidade`.

### 2.11 ZFM_ALC.lean

| linha | def | expressão | quantidade | classe |
|---|---|---|---|---|
| 85 | `aliqEf` | `10000 - reducao` | `reducao ≤ 10000`; `Cenario.reducao` não é limitado | OK-imp † |
| 281 | `fluxo` | `10000 - min c.revendeFora 10000` | `min` | OK-imp |
| 285 | `fluxo` (`cp447`) | `cp447b - mulBps cp447b c.revendeFora` | presumido após revenda fora da ZFM; ≤ só com `revendeFora ≤ 10000` (a L281 faz clamp; aqui não) | OK-imp † |
| 287 | `fluxo` (`s0`) | `dI - ci` | "saldo devedor antes dos presumidos"; o negativo (saldo credor) é tratado em `sg : Int` e `saldoI` | OK-int |
| 307 | `fluxo` (`nominal`) | `v2 - mulBps v2 b` | `b = min _ 10000` | OK-imp |
| 308 | `fluxo` (`trav`) | `saldoI - ress` | `ress ≤ saldoI` por `capRess_le_naive` (`ress = capRess ci n dI`, `saldoI = ci + n - dI` quando positivo) | OK-imp |
| 348 | `acumula` | `k.cp447 + k.cp450 + k.dup - k.trav` | presumido efetivo; `trav ≤ cp447 + cp450` (trav = `n - dI` quando `dI < n`, 0 caso contrário). Derivação por álgebra, não provada no Lean | OK-imp |
| 374 | `acumula` | `10000 - pctSaidaIbs c.cat` | `pctSaidaIbs_le` | OK-imp |
| 462 | `cruzaExercicio` | `mesEmissao - 1` | mês 1..12 (mês 0 daria 0) | OK-imp † |

Int deliberado: `saldoRemetente : Int` ("Int.ofNat 0 - Int.ofNat creditos", art. 445 § 2º), `sPos`, `sg`, `saldoI = (-sg).toNat`, `pagI = sg.toNat`, `receita : Int`; enunciado `cpSaidaIbs_le_debito` usa `(Int.ofNat dI - Int.ofNat cred).toNat`.

### 2.12 Certificates.lean
Sem definições (1 linha).

## 3. Observações transversais

- **Padrão de segurança dominante**: o projeto usa `min` ou guarda `if ... >` imediatamente antes da subtração (BensImoveis L244-245, L476, L482, SplitPayment e todas as `busca*`), e o negativo com significado jurídico é quase sempre modelado em `Int` (`baseBruta`, `margem`, `saldoFinalArt45`, `saldoRemetente`, `liquido`, `deltaGanho`, `ajusteMistura`).
- **Dependência de domínio não imposta no tipo**: percentuais em bps `≤ 10000` (`dBps`, `s`, `devolvidoBps`, `reducao`, `revendeFora`, `im`), `np ≤ n`, `tornaPagaNC ≤ valorDado`, `qtdPerdida ≤ qtd`, `cbsRefBps ≥ 10`. Os teoremas que importam já levam `hd : dBps ≤ 10000` ou `h2 : tornaPagaNC ≤ valorDado`. Quem reutilizar as defs com parâmetros livres deve manter essas pré-condições.
- **Teoremas verdadeiros por saturação** (valem sem a hipótese que o enunciado sugere): `perda_parcial_le` (Combustiveis), `t2_limite_pos_estorno_le` e `t2_art39_fecha_se_estorno_antes` (TeoremasBrechas). Não é erro, mas não dizem nada sobre o caso `qtdPerdida > qtd` / `e > cp`.
- **Estorno recalculado x limite de ressarcimento**: `CreditoPresumido.Flags.recalcExcede` já constata `estornoRecalc > cpNet`, e `TeoremasBrechas` (`t3_*`) prova o excesso; mas a seção de ressarcimento (`t2_*`, `semLastro`) só vale para `e ≤ cp`. A combinação (estorno recalculado maior que o apropriado alimentando `semLastro`) é o ponto onde a saturação em `cp - e` pode esconder valor com sentido jurídico. Não há `#eval` nem teorema que a explore hoje.
- Contagens aproximadas (±2) por causa da regra de agrupamento; nenhuma classificação RISCO depende dessa regra.

## 5. Teoremas: instâncias concretas x universalmente quantificados

Critério (heurístico, por parse sintático): "concreta" = a assinatura não tem binders antes do `:` (valores numéricos fixos, `decide`/`rfl`); "universal" = tem binders (`(x : T)`), mesmo que com hipóteses (ex.: `h : e ≤ cp`). Nenhum teorema tem `∀`/`∃` sem binders. `example` sem nome aparece como `example`. Total de 211 declarações `theorem`/`lemma`/`example`.

### BensImoveis
- Concretas (0): (nenhuma)
- Universais (16): `base_le_valor`, `deducoes_nao_excedem_valor`, `base_mais_deducoes`, `social_limitado`, `aliqLocacao_le_aliqAlienacao`, `aliqAlienacao_le`, `tributo_zero_sem_base`, `credito_adquirente_le_tributo`, `ret_sem_credito`, `materiais_limitados`, `credito_contrapartida_zero`, `credito_insumo_le_destaque`, `permuta_nc_literal_conserva`, `permuta_nc_sem_deducao_dupla`, `permuta_regreg_torna_dupla`, `baseParcela_le`

### Certificates
(sem teoremas)

### Combustiveis
- Concretas (1): `banda_respeitada_na_tabela`
- Universais (12): `tributo_resto_zero`, `incidencia_unica`, `cadeia_tipica_recolhe_uma_vez`, `revenda_sem_credito`, `credito_limitado_a_incidencia`, `consumo_proprio_credito_integral`, `simples_unificado_sem_credito`, `credito_mista_le_tributo_total`, `mistura_tributa_volume_efetivo`, `mistura_a_menor_ressarce`, `perda_parcial_revenda_sem_credito`, `perda_parcial_le`

### CreditoPresumido
- Concretas (6): `ressarcivel_coerente_rural`, `ressarcivel_coerente_transportador`, `ressarcimento_vedado`, `comercial_sem_residuos`, `agroindustria_sem_usado`, `cooperativa_beneficiamento_sem_presumido`
- Universais (13): `mulBps_le`, `capRess_le_naive`, `capRess_le_rr`, `capRess_eq_naive`, `excesso_ressarcimento`, `ressarcimento_fonte_nao_ressarcivel`, `anulBps_le`, `anulBps_exportacao`, `anulBps_isenta`, `estorno_proporcional_le`, `dCompra_le`, `anulacao_nao_cria_credito`, `presumido_rural_eh_liquido`

### NaoCumulatividade
- Concretas (0): (nenhuma)
- Universais (9): `devolucao_proporcional_le`, `devolucao_simetrica`, `credito_nunca_excede_destaque_sem_presumido`, `uso_consumo_sem_credito`, `simples_unificado_adquirente_sem_credito`, `aquisicao_nao_tributada_sem_credito`, `saida_isenta_anula_credito`, `utilizar_conserva`, `presumido_liquido_le`

### PlanosSaude
- Concretas (0): (nenhuma)
- Universais (8): `base_piso_zero_le_receitas`, `base_piso_zero_nula_se_deducoes_cobrem`, `passo_conserva`, `passo_le_piso_zero`, `credito_zero_se_deduzida`, `credito_despesa_le_destaque`, `plano_sem_convencao_sem_credito`, `plano_credito_le_debito`

### ServicosFinanceiros
- Concretas (1): `tarifa_bancaria_regime_geral`
- Universais (5): `aliquota_monotona`, `tributo_mono`, `sem_compensacao_nunca_negativo`, `simples_sem_credito`, `previdencia_sem_credito`

### SplitPayment
- Concretas (1): `simplificado_sem_credito`
- Universais (5): `retencaoPadrao_le`, `retencaoPadrao_conserva`, `retencaoPadrao_le_parte`, `sem_extincao_sem_credito`, `split_vinculado`

### TeoremasBrechas
- Concretas (4): `t1_valores_10000`, `t2_instancia_99999`, `t3_instancia_99999`, `prazo_max_valores`
- Universais (65): `t1_estorno_pis_cofins_nulo`, `t1_caixa_pis_cofins_compensado`, `t1_perda_compensado`, `t1_perda_ganho_dispensado`, `t1_sem_ganho_compensado`, `t1_perda_positiva`, `t1_ganho_positivo`, `t1r_dispensado`, `t1r_compensado`, `t1r_caixa_pendente`, `t1r_perda_sem_cbs`, `t1r_dispensado_positivo`, `t1r_comprador_nc`, `t2_ressarcimento_sem_lastro`, `t2_sem_lastro_positivo`, `t2_limite_pos_estorno_le`, `t2_usado_ibs`, `t2_usado_cbs`, `t2_usado_ibs_positivo`, `t3_mulBps_mono`, `t3_mulBps_estrito`, `t3_residuos_valores`, `t3_proporcional_igual_apropriado`, `t3_recalculado_excede`, `t3_recalculado_excede_estrito`, `t3_queda_estorno_menor`, `t3_rural_valores`, `t3_rural_excede`, `correcao_selic_iff`, `sem_correcao_ate_mes_seguinte`, `t2_art39_fecha_se_estorno_antes`, `t2_art39_persiste_se_estorno_depois`, `t2_art39_persiste_positivo`, `t4_art39_neutraliza_nominal`, `soma_eq_sum`, `sum_append'`, `sum_reverse'`, `retem_sequencia`, `retem_sequencia_integral`, `sum_floor_le`, `soma_distribuir_fecha`, `length_parcelas`, `sum_parcelas`, `length_distribuir`, `retencao_integral_split`, `t4_retencao_com_saldo_credor`, `t4_caixa_preso`, `t4_com_art39`, `t4_devolucao_excesso`, `t4_devolucao_excesso_positivo`, `s6_campos`, `s6_saldo_final`, `s6_excesso_recuperado`, `s6_saldo_a_recuperar`, `s6_aproveitamento`, `art29p1_nao_alcanca_s6`, `s6_custo_residual`, `t5_residuo`, `t5_sem_residuo`, `soma_replicate_um`, `soma_distribuir_iguais`, `t5_residuo_modelo`, `t5_fecha_resto`, `opSplit_credito_extinto`, `t5_credito_zera`

### Transicao
- Concretas (6): `icms_reduz_10_por_ano`, `pis_cofins_so_ate_2026`, `icms_iss_ate_2032`, `sem_lacuna_de_materia`, `compensacao_so_em_2026`, `substitutos_cobrem_revogacoes`
- Universais (1): `estorno_original_le`

### TransicaoPisCofins
- Concretas (8): `example` (x6), `arts_378_a_383_vigoram_antes_de_2027`, `dependencia_adct135_fecha`
- Universais (32): `t1b_sem379_compensado`, `t1b_sem379_dispensado`, `kTeste_le`, `t1b_com379_bruta_compensado`, `t1b_com379_pago_compensado`, `t1b_com379_dispensado`, `t1b_caixa_pendente_bruta`, `t1b_caixa_pendente_pago`, `perda_prazo_zero_iff`, `perda_total_sem_cbs`, `presumido_cum_nacional`, `presumido_cum_paridade`, `excedente_fornecedor_cumulativo`, `sem_credito_fora_do_par1`, `sem_credito_zero_ou_isento`, `simples_migrado_sem_credito`, `nao_regular_sem_credito`, `perde_credito_apos_junho`, `residuo12_lt`, `residuo12_zero_iff`, `usoPerde_le`, `usoPerde_integral`, `retencao_cortar_apos_uso_total`, `retencao_cortar_zero_se_cabe`, `saldo_sem_exportacao_so_cbs`, `saldo_exportacao_todos`, `remanescente48_le`, `remanescente48_zero_apos_48`, `imobilizado_cumulativo_sem_transicao`, `exposicao_comprador_nc`, `exposicao_comprador_cum`, `exposicao_comprador_positiva`

### ZFM_ALC
- Concretas (7): `pctSaidaIbs_informatica`, `pctSaidaIbs_intermediario`, `presumido_sem_ressarcimento`, `compensacao_segregada`, `saida_antes_da_conversao`, `cbs_presumido_excede_debito_reduzido`, `cbs_2pct_cabe_reduzido`
- Universais (11): `pctSaidaIbs_le`, `cpSaidaIbs_le_saldo`, `cpSaidaIbs_le_debito`, `alc_sem_ibs_saida`, `pagavel_100`, `cp447_ineficaz_100`, `prazo_presumido_igual_art54`, `conversao_48_meses`, `remetente_saldo_credor`, `estorno444_mesma_aliquota`, `cp444_eh_metade`
