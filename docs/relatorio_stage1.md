# Relatório da Etapa 1: auditoria formal (refeita com o parser corrigido)

Este relatório substitui a versão anterior, que listava 101 "defeitos". A revisão do parser mostrou que
quase todos eram artefatos da extração (ver seção final). Os números abaixo vêm do registro gerado por
`scripts/01_parse_planalto.py` sobre os snapshots de `data/raw_manifest.json`.

## Números

| Etapa | Quantidade |
|---|---:|
| Normas no corpus (CF/88 e ADCT contados à parte) | 15 |
| Nós no registro (todos os status) | 16.866 |
| Nós ativos | 15.300 |
| IDs ativos duplicados | 14 |
| Candidatos das regras determinísticas | 6.259 |
| Candidatos após o pré-filtro | 87 |
| Triados pelo Haiku | 87 |
| Defeitos atribuídos ao texto legal | 1 |
| Artefatos de extração | 32 |

Por categoria (defeitos): dead_or_revoked_reference 1

Os achados atribuídos ao texto legal são hipóteses do classificador e exigem conferência na fonte oficial.

## Defeitos atribuídos ao texto legal

- **LC87:art.20:par.4** (`dead_or_revoked_reference` -> `LC87:art.28`): O § 4º do art. 20 manda seguir 'a forma do art. 28' para deliberação dos Estados, mas o art. 28 da LC 87/96 está marcado como vetado no registro (registry.txt e vigencia.json). A remissão aponta para dispositivo sem conteúdo normativo, e isso aparece no próprio texto da lei. A remissão 'parágrafo anterior' (§ 3º, ativo) está correta. Vale confirmar o veto no texto do Planalto antes de publicar a conclusão.
  - Conferido no registro: `LC87:art.20:par.4` remete à "forma do art. 28" e `LC87:art.28` é "Art. 28.(VETADO)".

## Artefatos de extração apontados pela triagem

- **CTN:art.21** (`extraction_artifact` -> `CTN:art.21`): Há duas entradas ativas com o mesmo ID. A entrada da linha 785 aparece depois de CTN:art.216, fora da sequência, e o texto tem o número de nota de rodapé "7" colado ("Art. 21 7 ."). Isso indica artefato da extração do HTML, e não repetição de numeração na lei. A entrada correta é a da linha 57.
- **CF88:art.7:inc.XXIX:al.a** (`extraction_artifact` -> `CF88:art.7:inc.XXIX:al.a`): O texto "a) b)" é só um fragmento de extração. Os parênteses são marcadores de alínea ("a)" e "b)"), e o balanceamento de "(" e ")" dá falso positivo. O conteúdo real da alínea foi perdido na captura. Não há parêntese não fechado na lei.
- **CF88:art.12:inc.I:al.c** (`extraction_artifact` -> `CF88:art.12:inc.I:al.c`): Há duas entradas ativas com o mesmo ID (linhas 1006 e 1007) para um texto que aparece uma só vez na Constituição, com a redação dada pela EC 54/2007. A duplicação vem do parser, não da lei.
- **CF88:art.92:inc.I** (`extraction_artifact` -> `CF88:art.92:inc.I`): O texto "I-A o Conselho Nacional de Justiça" é um inciso I-A inserido pela EC 45/2004. O parser perdeu o sufixo "-A" e registrou o nó como "I", o que cria a duplicação com o inciso I real. A lei está correta, é o sufixo que falta no registro.
- **CF88:art.96:inc.II:al.b** (`extraction_artifact` -> `CF88:art.96:inc.II:al.b`): A alínea "b" tem três entradas (linhas 2096–2098): uma marcada como superseded e duas como active. O texto citado é a redação dada pela EC 41/2003, que é a versão vigente. A versão anterior não foi marcada como superseded no registro, o que é uma falha de extração, não de redação.
- **CF88:art.109:inc.V** (`extraction_artifact` -> `CF88:art.109:inc.V`): O texto é "V-A as causas relativas a direitos humanos", inciso inserido pela EC 45/2004. O sufixo "-A" foi perdido na extração, o que gera a duplicata com o inciso V. A lei numera o dispositivo corretamente como V-A.
- **CF88:art.155:inc.I** (`extraction_artifact` -> `CF88:art.155:inc.I`): O inciso I do art. 155 aparece duas vezes como ativo (linhas 2813 e 2819), com o mesmo texto da redação dada pela EC 3/1993. Trata-se de duplicata causada por uma versão antiga não marcada como superseded, e não de numeração duplicada na lei.
- **CF88:art.155:inc.II** (`extraction_artifact` -> `CF88:art.155:inc.II`): O inciso II aparece duas vezes como ativo (linhas 2817 e 2820). O texto traz a anotação "(Vide Emenda Constitucional nº 132, de 2023) Vigência", que é metadado de página e não conteúdo da lei. A duplicação é do registro.
- **CF88:art.155:par.2** (`extraction_artifact` -> `CF88:art.155:par.2`): O § 2º aparece duas vezes como ativo (linhas 2834 e 2835), com a mesma anotação "(Vide Emenda Constitucional nº 132, de 2023) Vigência". A duplicação vem da extração, não da lei.
- **CF88:art.170:inc.IX** (`extraction_artifact` -> `CF88:art.170:inc.IX`): O inciso IX aparece duas vezes como ativo (linhas 3310 e 3311), com o mesmo texto da redação dada pela EC 6/1995. A duplicação é do registro; o texto da lei não repete o inciso.
- **ADCT:art.72:par.4** (`extraction_artifact` -> `ADCT:art.72:par.3`): A remissão 'parágrafo anterior' resolve para o § 3º do art. 72, que existe com status active. O registro traz também uma versão superseded do § 3º e do § 4º, que é a redação anterior à EC 10/1996. Esse conflito de versões é artefato da extração, e a redação vigente do § 4º (com a menção à EC 10/1996) está correta. 'Artigos 158, II e 159 da Constituição' remete à CF, que não tem prefixo no registro, logo é referência externa válida.
- **LCP214:art.444:par.4:inc.II** (`extraction_artifact` -> `LCP214:art.444:par.4:inc.II`): O mesmo ID aparece duas vezes, ambas como active, com textos diferentes: uma é o 'II - não se comprove o ingresso do bem...; e' e a outra é 'II - o bem seja revendido para fora da ZFM...'. Isso é colisão de IDs no registro, não duplicação de versão. A numeração 'II' repetida no mesmo §4º pode ser erro de numeração do próprio texto, mas o registro não permite confirmar isso sem o texto oficial. Por isso não classifico como falha da lei sem essa checagem. Recomenda-se verificar o texto oficial de 444 §4º.
- **LCP214:art.462:par.4:inc.II** (`extraction_artifact` -> `LCP214:art.462:par.4:inc.II`): Mesmo padrão do art. 444 §4º II: o ID está duplicado com dois textos distintos (ambos active), um sobre 'ingresso do bem na Área de Livre Comércio' e outro sobre 'revendido para fora da ALC'. É colisão de IDs no registro. A numeração 'II' repetida deve ser conferida no texto oficial, mas o registro não basta para afirmar falha da lei.
- **LCP214:art.516:q36.art.25-B** (`extraction_artifact` -> `LCP214:art.516:q36.art.25-B`): A aspa de abertura não é fechada porque o texto continua no parágrafo único, que o registro traz como nó separado (LCP214:art.516:q36.art.25-B:par.unico). O corte é artefato de extração do parágrafo. A remissão ao art. 18-A é à LC 123, externa ao registro. Não há falha de redação.
- **LCP214:art.517:q53.art.38-A** (`extraction_artifact` -> `EXTERNO:LC 123/2006 art. 25 (ausente do registro)`): A remissão ao 'art. 25' da LC 123 não tem nó correspondente no registro. Esse é o limite de extração (artigo-alvo ausente), e não erro da lei, que faz referência ao art. 25 do próprio regime do Simples. A aspa de abertura sem fechamento também é corte de transcrição.
- **DEC12955:art.2** (`extraction_artifact` -> `DEC12955:art.2`): O '(' final abre a citação hiperlinkada '(Art. 3º da LC 214...)'. No HTML da Planalto o ')' de fechamento fica em outra tag, separada do texto do caput. O parser perdeu esse fechamento. Os parênteses estão balanceados na fonte, então não há defeito de redação.
- **DEC12955:art.3** (`extraction_artifact` -> `DEC12955:art.3`): O '(' final abre a citação hiperlinkada '(Art. 492 da LC 214...)', cujo ')' está em tag separada no HTML da Planalto (conferido). O parser não juntou o fechamento. Não há defeito na norma.
- **DEC12955:art.4** (`extraction_artifact` -> `DEC12955:art.4`): O '(' final abre a citação hiperlinkada '(Art. 4º da LC 214...)', cujo ')' está em tag separada no HTML da Planalto (conferido). Os parênteses estão balanceados na fonte e a falha é do parser.
- **DEC12955:art.5** (`extraction_artifact` -> `DEC12955:art.5`): Mesmo padrão dos arts. 2º a 4º: o '(' final abre uma citação hiperlinkada à LC 214 cujo ')' fica em tag separada. Não conferi este trecho individualmente no HTML bruto, mas o padrão é idêntico ao confirmado nos arts. 2º, 3º e 4º.
- **DEC12955:art.62:par.unico** (`extraction_artifact` -> `DEC12955:art.62:par.unico`): O '(' final introduz a lista de critérios (incisos I a IV), e o ')' de fechamento de uma citação de nota foi separado pelo parser. O padrão é o de nota dividida do parágrafo. Não é defeito da norma. Não conferi individualmente no HTML bruto.
- **DEC12955:art.89** (`extraction_artifact` -> `DEC12955:art.47`): O '(' final abre a citação hiperlinkada à LC 214 (arts. 47 a 61, ou seus equivalentes). O ')' de fechamento foi separado pelo parser. O padrão é de nota dividida e não é defeito da norma. Não conferi individualmente no HTML bruto.
- **DEC12955:art.239:par.7** (`extraction_artifact` -> `DEC12955:art.239:par.7`): No HTML da Planalto a citação editorial '(Art. 41, § 3º, e art. 165 da LC 214...)' está sem o '(' de abertura, e só o ')' aparece. A falta está na marcação da fonte, e a citação é nota editorial, não texto normativo. O original do DOU não foi conferido. Por isso classifico como artefato de extração, sem defeito atribuível à lei.
- **DEC12955:art.396** (`extraction_artifact` -> `DEC12955:art.396`): No HTML da Planalto a citação editorial '(Art. 273, da LC 214...)' é seguida de um ')' extra e de aspas, na mesma tag. É um resíduo da marcação da fonte, não do texto normativo. O original do DOU não foi conferido. O desbalanceamento é inverso ao de parêntese não fechado, então a categoria é a de artefato de extração.
- **DEC12955:art.420** (`extraction_artifact` -> `DEC12955:art.420`): No HTML bruto a citação '(Art. 47 a art. 56 da LC 214...)' é hiperlinkada e seu ')' fica em outra tag, que o parser não capturou. A fonte está balanceada, então não há defeito da norma.
- **DEC12955:art.468** (`extraction_artifact` -> `DEC12955:art.468`): O '(' final introduz os incisos I e II, e o ')' de fechamento de uma nota ou citação foi separado pelo parser. O padrão é o de nota dividida. Não é defeito da norma. Não conferi individualmente no HTML bruto.
- **LEI9718:art.5:par.18** (`extraction_artifact` -> `LEI9718:art.5:par.17`): A nota editorial '(Vide Medida Provisória nº 497, de 2010)' aparece no HTML da Planalto sem o '(' de abertura, e o parser a juntou ao parágrafo. O ')' extra é um resíduo dessa nota. O parágrafo cita o § 17 do mesmo artigo, que existe no registro como nó ativo. O texto normativo não tem defeito.
- **LEI10637:art.5** (`extraction_artifact` -> ``): O artigo é 'Art. 5º-A' (ZFM, alíquota zero), mas o sufixo '-A' se perdeu na extração e o nó foi registrado como art.5. Por isso há duas linhas LEI10637:art.5 ativas (linhas 14967 e 14975). O ID correto seria LEI10637:art.5-A, que não está no registro. Não há numeração duplicada na lei.
- **LEI10637:art.29:par.4** (`extraction_artifact` -> `LEI10637:art.29:par.4`): O texto extraído termina em '(Redação dada pela Lei nº 13755, de 2018' sem o parêntese de fechamento. Isso indica perda de caractere na extração do HTML, não defeito da lei. O nó LEI10637:art.29:par.1 (citado no caput e § 1º) está ativo no registro, então a referência interna é válida.
- **LEI10833:art.76:par.5-A** (`extraction_artifact` -> `LEI10833:art.76:par.5`): O texto tem '(Incluído pela Lei nº 13.043, de 2014)' sem o parêntese de abertura, e o rótulo '§ 5 o -A' está fragmentado. Isso é perda de formatação na extração. O par.5 citado no texto existe no registro como ativo (há também uma versão superada do mesmo nó, que é artefato de versão antiga), então a remissão é válida.
- **LC160:art.10** (`extraction_artifact` -> `LC160:art.10`): O registro tem três entradas para LC160:art.10: uma superada (linha 16621) e duas ativas (linhas 16622 e 16627). A segunda ativa aparece depois dos nós q2.art.9 do art. 11, o que sugere que um trecho de texto citado de outra lei (Lei 12.973, art. 30) foi anexado como se fosse o art. 10 da LC 160. A lei tem um único art. 10, então a duplicidade vem da extração e não da numeração da lei.
- **DEL406:art.2:par.10** (`extraction_artifact` -> `DEL406:art.2:par.9:al.a`): O § 10 remete à 'alínea a do parágrafo anterior' (§ 9). No registro, DEL406:art.2:par.9 não tem filhos de alínea, o que indica que as alíneas não foram capturadas na extração. A remissão é válida no texto da lei; o problema é a ausência do nó-alvo no registro. A referência ao 'art. 23, § 6º' da Constituição é externa e válida.
- **DEL406:art.9:par.5:inc.I** (`extraction_artifact` -> `DEL406:art.9:par.5:inc.I`): O registro tem duas entradas ativas para DEL406:art.9:par.5:inc.I (linhas 16744 e 16745). O texto do inciso I é um só, com a inserção pela LC 100/1999. A duplicidade é artefato de extração, provavelmente pela captura dupla do mesmo dispositivo, e não numeração repetida na lei.

## IDs ativos duplicados que restam

`CF88:art.109:inc.V`, `CF88:art.12:inc.I:al.c`, `CF88:art.155:inc.I`, `CF88:art.155:inc.II`, `CF88:art.155:par.2`, `CF88:art.170:inc.IX`, `CF88:art.92:inc.I`, `CF88:art.96:inc.II:al.b`, `CTN:art.21`, `DEL406:art.9:par.5:inc.I`, `LC160:art.10`, `LCP214:art.444:par.4:inc.II`, `LCP214:art.462:par.4:inc.II`, `LEI10637:art.5`

## O que mudou em relação à versão anterior (101 achados)

Dos 101 achados antigos (CTN 40, LC 214 40, Decreto 12.955 21), conferidos contra o registro novo:

| Achado antigo | Qtde | Situação no registro novo |
|---|---:|---|
| `duplicate_numbering` com destino indicado diferente da origem (ex.: `CTN:art.161:par.1` → `art.162`, `LCP214:art.7` → `art.7-A`) | 56 | ID deixou de ser duplicado e o destino indicado existe |
| `duplicate_numbering` com destino igual à origem | 38 | ID deixou de ser duplicado |
| `duplicate_numbering` que persiste | 2 | continua duplicado (listado acima) |
| `dead_or_revoked_reference` (`LCP214:art.517`) | 1 | o destino era o bloco parcial citado da LC 123, não a LC 123 |
| `unclosed_parenthesis` | 4 | texto ainda desbalanceado; reclassificado pela triagem nova |

Causas: (i) HTML malformado no CTN (`<b><p></b>`, `</font></font>`), que fazia o parser perder os
cabeçalhos dos arts. 104, 112, 133, 144, 162, 164, 173 e 187 e pendurar os incisos no artigo anterior;
(ii) regex que não capturava o sufixo depois do ordinal (`Art. 7º-A`, `§ 1º-A`, `Art. 8 o -A`);
(iii) remissões no início de um bloco (`art. 1º da Lei nº ...`, no Decreto 12.955) lidas como cabeçalho.

Além disso, a CF/88 inteira estava rotulada como ADCT (o título do ADCT aparece no índice), o que gerava
206 IDs duplicados excluídos do relatório antigo. Os testes em `tests/test_parser.py` cobrem cada um
desses casos.
