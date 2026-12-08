# Roteiro oral — 15 minutos

O formato original (Beamer 4:3, Singapore, sumários automáticos e numeração nativa) foi preservado. A exposição principal tem 13 quadros numerados (capa + 12 de conteúdo), além do sumário geral e dos três sumários automáticos de seção. A duração planejada inclui essas quatro transições; material de apoio e referências não integram a exposição.

| Quadro | Duração | Acumulado | Fala e ênfase |
|---|---:|---:|---|
| Capa | 0:20 | 0:20 | Tema e caráter de demonstração alternativa. |
| Sumário geral + Fundamentos | 0:15 | 0:35 | Anunciar os três blocos. Não ler o sumário duas vezes. |
| Problema e objetivo | 0:45 | 1:20 | Euclides já existe; o problema é formalizar o método e sua corretude. |
| Complexidade relativa | 1:10 | 2:30 | Definir K_D, explicar 7 descrições para 8 palavras e o argumento geral. |
| Sumário: Demonstração | 0:08 | 2:38 | Passar diretamente à hipótese de finitude. |
| Hipótese de finitude | 0:55 | 3:33 | Fixar P; fatores com expoente zero; lista integra o método. |
| Sentinela | 1:05 | 4:38 | Explicar little-endian, perda de zeros e identidade logarítmica. |
| Código bar | 1:10 | 5:48 | Colisão da concatenação, controle, dado, parada, sufixo e comprimento. |
| Descrição por expoentes | 1:10 | 6:58 | Percorrer w → 40 → (3,0,1) → fita → w; exemplo de recuperação, não compressão. |
| Cota de comprimento | 1:15 | 8:13 | Divisibilidade implica 2^e <= n; e <= L; custo por expoente e soma. |
| Crescimento | 1:25 | 9:38 | A(0)<=B(0); fatores de A crescem no máximo 2 cada, B cresce 16; estrito ao trocar k+1 por k. |
| Contradição | 1:05 | 10:43 | Fixar o mesmo método antes da palavra incompressível; explicar cada desigualdade. |
| Sumário: Formalização e resultados | 0:08 | 10:51 | Transição para implementação. |
| Lean | 1:05 | 11:56 | Basic: sentinela; SelfTerminatingCode: recursão e indução; InfinitudePrimes: reconstrução e teorema; audit separado. |
| Auditoria | 1:15 | 13:11 | Controle positivo, dependências proibidas e requeridas, axiomas e limites da auditoria. |
| Considerações finais | 0:45 | 13:56 | Retomar contribuições e encerrar. |

Margem estimada: 1 min 04 s. Não ler os slides literalmente. As transições são breves e já estão incluídas. Usar os quadros de apoio apenas em resposta a perguntas.

## Questões de arguição

- Por que o método de descrição deve ser fixado antes de escolher a palavra?
- Por que a sentinela preserva zeros de ordem alta e implica log2(N(w)) = L?
- Por que um bit de dados igual a 1 não termina a leitura do código?
- Por que a prova de recuperação do sufixo é necessária para listas de expoentes?
- Qual a diferença entre h_all e h_primes?
- Por que a testemunha L = 2^(4k+4) é suficiente?
- O que Computation.pure e a coerção de ENat significam?
- Por que a auditoria não é uma demonstração de independência lógica absoluta?

## Compilação

No diretório docs/presentation, execute:

    latexmk -pdf main.tex

As figuras PNG referenciadas são counting.png, sentinel.png, bar_encoding.png, exponent_encoding.png e architecture.png. O layout e as configurações visuais originais foram mantidos; o conteúdo e a organização das seções foram adaptados ao novo escopo. A exposição é planejada para 15 minutos, mas a duração efetiva depende do ensaio.
