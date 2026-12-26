# Defeitos conhecidos do registro

Limites da extração e da fonte, para quem for citar um dispositivo. Na dúvida, abra o texto oficial.

**Texto oficial atrasado.** O snapshot da LC 214 é de 08/12/2026, anterior à LC 242, de 18/12/2026, que mudou os arts. 10-A, 12, 80, 170, 170-A, 283, 284 e 287, com efeitos em 1º/1/2027. O texto novo está em `LC242:art.3`. A página da Lei 7.689 (CSLL), de 25/12/2026, traz só um "Vide" à Lei 15.588, que fixa em 25% a alíquota dos bancos; o texto novo está em `LEI15588:art.16`.

| Tipo | Onde |
|---|---|
| Norma citada e ausente | CLT (DL 5.452); tabela da TIPI (anexo do Decreto 11.158); demais em `data/corpus/normas_ausentes.json` |
| Mais de um texto ativo com o mesmo ID | nós marcados com `"ambiguo": true` (152 artigos e parágrafos, entre eles `LEI12973:art.20`, `LEI12973:art.25`, `LEI10637:art.5`, `LC123:art.18:par.1`, `LEI15504:art.2:par.4`, `LEI12024:art.2` e `LEI9064:art.3`) |
| Redação antiga ainda ativa, porque o Planalto não a risca | `LEI8981:art.57`, `LEI10560:art.5`, `LEI9250:art.3`, `LEI7689:art.3:par.unico` |
| Artigos com sufixo juntados ao artigo principal | Lei 8.212, arts. 22-A, 22-B e 25-A |
| Artigo sem ID próprio | RIR, art. 758 (dentro de `RIR:art.757`) |
| Anexo ou tabela com ID enganoso | alíquotas do ITR em `LEI9393:art.24` (linhas); anexos XVIII a XXIII da LC 214 como `anexo.I.v2` e seguintes; Anexo I da LC 123 com a tabela de 2018 (a de 2027 e 2028 está em `LCP214:anexo.I.v2`); `RPS:art.198` sem a tabela |
| Fórmula mutilada | `MP1399:art.8:par.4:inc.I` (o texto correto está em `LEI15588:art.24:par.4:inc.I`) |
| Títulos de capítulo e assinaturas gravados como texto do artigo anterior | geral |
| Texto citado gravado como artigo da lei alteradora | LC 227 (arts. 341-G, 341-H, 471 e seguintes), LC 236 (arts. 208-A a 208-J), Lei 15.502 |
| Redação anterior que falta | `CTN:art.138` e `CTN:art.146`, antes da LC 236 |
