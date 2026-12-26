# Modelo de decisão com regras, princípios e postulados

Como estruturar uma decisão jurídica para que a conclusão venha das premissas, e não o contrário, e o que dessa estrutura pode ser provado. Não é preciso saber Lean para ler esta página. O código está em `lean/BrTaxChecks/ModeloDecisao.lean`.

## Resposta curta

1. **Dá para impedir a inversão quando a margem tem um só resultado.** Fixados os fatos e as normas, se todas as respostas possíveis levam ao mesmo lugar, a preferência do julgador não muda o resultado. Isso está provado. Quantos casos reais são assim, o modelo não diz.
2. **A ponderação sozinha não impede.** Com peso livre, qualquer medida que tenha algum ganho e algum custo pode ser aprovada ou reprovada. Também está provado. O que limita é usar os mesmos pesos em casos que opõem os mesmos princípios.
3. **Nos casos em aberto, o modelo não elimina a escolha: mostra onde ela está.** Ele lista os conceitos, as leituras e os pesos que mudam o resultado e exige motivo para cada um. A dosagem dentro de uma faixa ("até 12 anos") também exige motivo.
4. **O modelo não lê intenção.** Quem decide antes e busca razões depois passa na auditoria se escolher um resultado possível e motivar os pontos decisivos. Esse limite também está provado.

## Os três tipos de norma

| Tipo | Estrutura | No modelo | Quando atua |
|---|---|---|---|
| **Regra** | Se X (fato), então Y (dever) | Condições (fatos provados ou conceitos abertos), consequência e faixa ("até 12 anos") | Sempre que todas as condições ocorrem: tudo ou nada |
| **Princípio** | Para X (estado ideal), então Y (ações) | Medida que realiza um princípio à custa de outro, com intensidade de 0 a 3 dos dois lados | Lacuna (na ordem do CTN, em matéria tributária; na da LINDB, nas demais) e conflito que os critérios não resolvem |
| **Postulado** | Como resolver conflito entre as outras | Critérios da LINDB (entre regras) e proporcionalidade (entre princípios) | Quando há conflito |

A proporcionalidade tem base no direito positivo: o `DEL4657:art.20:par.unico` exige demonstrar necessidade e adequação "inclusive em face das possíveis alternativas", o `DEC9830:art.3:par.3` cita a proporcionalidade e a razoabilidade, e o `CTN:art.113-A`, de 2026, aplica as duas às penalidades tributárias.

## O caminho da decisão

```
1. Fatos provados
2. Qualificação ........... conceitos abertos respondidos, com motivo
3. Regras aplicáveis ...... filtro da base inteira, não uma lista escolhida
4. Há conflito? ........... LINDB: vigência, revogação, hierarquia, especialidade, cronologia
5. Nenhuma regra? ......... lacuna: CTN 108 (tributário) ou LINDB 4º; se nada couber, não há dever (CF, art. 5º, II)
6. Conflito sem solução? .. proporcionalidade: adequação, necessidade, sentido estrito
7. Norma individual ....... resultado e, se houver, medida dentro da faixa
```

O julgador informa os passos 1 e 2 e, no passo 6, as alternativas, a intensidade de cada ganho e de cada restrição e os pesos. No passo 7, escolhe a medida dentro da faixa. **Ele não informa o resultado.** Se as premissas não bastam, a saída é "não decide": faltam razões, e o modelo não inventa uma.

### Os três exames da proporcionalidade

- **Adequação:** a medida realiza algo do fim buscado.
- **Necessidade:** nenhuma alternativa, para o mesmo fim, é ao menos tão eficaz e menos restritiva.
- **Sentido estrito:** o ganho, com o seu peso, supera a restrição, com o seu. No empate, a medida cai.

Além disso, a restrição nunca pode ser total. É assim que o modelo garante que os dois princípios sobrevivam, em intensidades diferentes.

Os dois primeiros exames não usam pesos. Uma medida desnecessária cai com qualquer preferência do julgador. Por isso, listar as alternativas é a parte mais importante da motivação.

## Exemplo: homicídio

Regra 1: se matar, prisão de até 12 anos. Regra 2: se matar reagindo a agressão injusta, com moderação, não há pena. "Com moderação" é conceito aberto. A faixa vem do enunciado do projeto; o Código Penal não está no registro.

| Situação | Resultados possíveis | O que precisa de motivo |
|---|---|---|
| Não houve agressão prévia | Só a regra 1 | A condenação, não; a pena, sim: por que 10 anos, e não 6 |
| Houve agressão prévia | Regra 1 ou regra 2 | Se a reação foi moderada |

A auditoria de cinco decisões:

| Decisão | O que a auditoria aponta |
|---|---|
| Sem agressão, condena a 10 anos e motiva a pena | Nada |
| Sem agressão, condena a 10 anos sem motivar a pena | Dosagem sem motivo |
| Sem agressão, condena a 13 anos | Medida fora da faixa |
| Com agressão, absolve sem dizer por que a reação foi moderada | Ponto decisivo sem motivo |
| Sem agressão, absolve por legítima defesa | O resultado não decorre das premissas |

A última é a decisão invertida típica: escolheu absolver e invocou a excludente. Como o fato que a regra exige não ocorreu, a retórica não a salva.

## A auditoria

Dada uma decisão pronta, o modelo aponta até oito defeitos:

1. juízo incompleto: ponto em aberto que não foi respondido;
2. regra aplicável que não foi examinada;
3. alternativa que não foi considerada;
4. consequência prática que não foi considerada (`DEL4657:art.20`);
5. ponto decisivo sem motivo (`DEC9830:art.2:par.2`);
6. medida fora da faixa da regra aplicada;
7. medida dentro da faixa, mas sem motivo para o valor escolhido;
8. resultado que não decorre das premissas.

A lista sai vazia se, e só se, a decisão cumpre todos os requisitos. Se duas decisões limpas chegam a resultados diferentes, há um conceito, uma leitura ou um peso em que divergem, e a discussão pode se concentrar nele. Se o resultado é o mesmo e só a pena difere, as duas tiveram de motivar a dosagem.

## Coerência entre casos

Um julgador aprova uma medida que traz ganho 1 e custo 2 e, em outro caso com os mesmos princípios, reprova uma de ganho 2 e custo 1. Nenhum par de pesos justifica as duas. O teorema dá o critério exato: as decisões são conciliáveis só quando a relação entre ganho e custo da medida aprovada é maior que a da reprovada. O teste dispensa conhecer os pesos do julgador, mas usa as intensidades declaradas e só vale quando a segunda medida caiu no exame em sentido estrito, e não por ser desnecessária ou por anular o outro princípio.

## O que o modelo não faz

- **Não vê a ordem em que o julgador pensou.** Complemento de procedimento, fora do Lean: registrar os juízos e os pesos, com data, **antes** de calcular o resultado.
- **Não mede pesos nem intensidades.** Eles são declarados. Os pesos entram na lista de pontos decisivos; **as intensidades, as alternativas, os fatos e a base de regras, não**. O modelo os toma como dados, não testa o efeito de mudá-los e não cobra motivo. Nos casos de ponderação, a inversão ainda pode se esconder aí.
- **Não avalia a qualidade do motivo**, só a sua existência.
- **Não garante que a base de regras esteja completa.** Norma omitida da base não é acusada.
- **Não valora prova.**
- **Não formula a norma que preenche a lacuna.** Diz qual meio usar (analogia, princípios, equidade) e quais efeitos são proibidos; a construção da regra fica com o julgador.

## Escolhas a confirmar pelo revisor

1. **Quando os princípios entram.** Na formulação original do projeto, quando duas regras conflitam, a ponderação dos princípios diz qual prevalece. No modelo, os critérios da LINDB vêm antes, e a ponderação fica para o conflito que eles não resolvem. A razão: se a ponderação viesse primeiro, o peso livre alcançaria todo conflito entre regras.
2. **A quem se dirigem os princípios.** O ponto de partida é que são comandos ao legislador. A LINDB, art. 20, e o `CTN:art.113-A` também os impõem a quem decide, e o modelo os usa assim.
3. **Regra que viola princípio constitucional.** O modelo não afasta regra por ponderação. A norma constitucional precisa entrar na base como norma superior.
4. **Empate.** A restrição que só empata com o ganho cai. A alternativa é deferir ao legislador.
5. **Razoabilidade.** Está dentro da proporcionalidade, e não como postulado separado.
