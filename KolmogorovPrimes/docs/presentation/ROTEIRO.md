# Roteiro oral — 15 minutos

O núcleo tem 13 slides (14 min 05 s de fala + 55 s de margem). Os slides de apoio e referências não integram a exposição cronometrada. Não leia o texto literalmente; explique as relações matemáticas. A palavra incompressível não precisa ser encontrada, e o exemplo de 40 não deve ser apresentado como compressão.

| Slide | Duração | Acumulado | Fala e ênfase |
|---|---:|---:|---|
| 1 — Capa | 0:25 | 0:25 | Apresente o tema e diga que se trata de uma demonstração alternativa formalizada, não de um teorema novo. |
| 2 — Problema | 0:55 | 1:20 | A Mathlib já contém Euclides. O desafio é construir um método de descrição comprovadamente correto e mostrar que a prova não reutiliza os resultados identificados de infinitude. |
| 3 — Incompressibilidade | 1:15 | 2:35 | Defina K_D como menor descrição relativa a D. Conte 7 descrições menores que 3 e 8 palavras. Como D é determinístico, existe pelo menos uma palavra sem descrição curta. A contagem vale para qualquer L; não identifica a palavra. |
| 4 — Finitude | 1:00 | 3:35 | Assuma uma lista fixa de todos os primos, sem repetição. Explique fatoração única, expoentes zero e por que a lista não precisa ser transmitida: integra o método fixo. O exemplo 360 usa uma lista apenas ilustrativa. |
| 5 — Sentinela | 1:10 | 4:45 | Leia os bits da esquerda para a direita em ordem little-endian. Sem sentinela, 1, 10 e 100 representam o mesmo número. Acrescentar 1 distingue os valores e torna n positivo. Como a potência mais alta é 2^L, log2 inteiro de n é L. |
| 6 — Código bar | 1:15 | 6:00 | Mostre a colisão das concatenações sem delimitadores. Cada par começa com 0 e carrega um dado; 1 em posição de controle termina a leitura. Explique por que um 1 de dado não termina o código. O comprimento é 2 vezes o número de dados mais 1; a recuperação preserva o sufixo. |
| 7 — Exemplo | 1:10 | 7:10 | Percorra w → 40 → (3,0,1) → fita 01011 1 011 → expoentes → 40 → w. Destaque que a lista de primos é a mesma na codificação e decodificação. A fita de 9 bits é maior que o exemplo de 5 bits; aqui se prova a ideia de recuperação, não a redução. |
| 8 — Cota | 1:15 | 8:25 | Como p^e divide n positivo, p^e <= n; p >= 2 implica 2^e <= n. Logo e <= L. Cada expoente tem no máximo ell(L)+1 bits e bar duplica e acrescenta 1. Somar os k custos fornece a cota. |
| 9 — Crescimento | 1:25 | 9:50 | Escolher L=2^(4k+4) é suficiente, não ótimo. Mostre A(0)=11<=16=B(0). No passo indutivo, cada fator de A cresce por no máximo 2; B cresce 16 vezes. Daí A<=B, e a troca de k+1 por k torna a desigualdade estrita. Não tente explicar cada tática aqui. |
| 10 — Contradição | 1:10 | 11:00 | Fixe P e D_P antes de escolher w. Use incompressibilidade, validade da descrição e cota estrita no mesmo método. Leia a cadeia da esquerda para a direita. L<L encerra a hipótese de finitude. Universalidade não é necessária. |
| 11 — Lean | 1:05 | 12:05 | Basic: representação; SelfTerminatingCode: código e inversão; InfinitudePrimes: aritmética, composição e teorema. Computation.pure embute o resultado, não declara tempo constante. Mostre o enunciado sem hipóteses extras. DependencyAudit inspeciona a prova posteriormente. |
| 12 — Validação | 1:15 | 13:20 | A compilação foi bem-sucedida. O controle precisa detectar a prova existente, e a análise do alvo rejeita os seis nomes identificados. A busca encontrou os resultados pretendidos de fatoração e incompressibilidade. Explique os 3 axiomas e a ausência de sorryAx; 9.170 é o número de declarações visitadas, não de teoremas próprios. |
| 13 — Conclusão | 0:45 | 14:05 | Retome as quatro contribuições. Não reivindique ineditismo; o valor está em tornar os passos implícitos verificáveis. Encerre e reserve tempo. |

## Perguntas de arguição para os slides de apoio
- Por que a lista de todos os primos aparece em uma hipótese e não como algoritmo real?
- Por que `h_all` e `h_primes` são diferentes?
- Como `decodeBar_append` é provado por indução e por que se preserva o sufixo?
- Por que `Computation.pure` não significa que a decodificação tem tempo constante?
- O que `ENat.natCast_le_natCast.mp` faz?
- Por que não é necessário o teorema da invariância?
- Por que a auditoria não prova independência lógica absoluta?

## Compilação
A partir deste diretório:

```bash
latexmk -pdf main.tex
```

Ou: `pdflatex main.tex`, `bibtex main`, `pdflatex main.tex` duas vezes.

A versão antiga do PDF foi retirada da árvore atual porque apresentava resultados de outro escopo. Ela permanece acessível no histórico Git. Os PNGs novos e a imagem de arquitetura são os únicos gráficos referenciados nesta apresentação. As figuras antigas não foram removidas para preservar o material histórico.
