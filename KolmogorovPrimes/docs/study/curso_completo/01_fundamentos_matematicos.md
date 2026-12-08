# 1. Fundamentos matemáticos — começando do zero

[Voltar ao índice](README.md) · [Próximo: Lean e lógica](02_lean_e_logica.md)

Este capítulo é uma preparação para ler o código. As definições e os resultados usados pelo projeto serão formalizados nos capítulos seguintes. Os exemplos deste guia são explicações didáticas adicionais; não são novos teoremas do repositório.

## 1.1. O que se quer provar?

A afirmação "existem infinitos números primos" não significa que exista um número chamado infinito, nem que seja possível escrever uma lista infinita no computador. Significa que **nenhum conjunto finito de primos contém todos os primos existentes**.

O projeto demonstra essa afirmação por uma rota diferente da prova de Euclides: parte de uma propriedade sobre a quantidade de descrições binárias possíveis. A versão estendida também estabelece relações entre a fatoração de um número e o comprimento de uma descrição de sua palavra binária associada.

Antes de entrar nessas relações, será necessário compreender sete ferramentas: números naturais, potências, divisibilidade, fatoração, listas de bits, logaritmos e contagem.

## 1.2. Números naturais, igualdade e ordem

Os naturais são 0, 1, 2, 3, ...; no Lean, o tipo é ℕ ou Nat. Um natural não pode ser negativo. A operação de subtração nesse tipo é truncada: 2−5 = 0. Isso não acontece em ℤ, o conjunto dos inteiros. O projeto evita subtrações problemáticas e utiliza relações como n ≠ 0 para garantir positividade.

| Símbolo | Leitura | Exemplo |
|---|---|---|
| = | igual | 2+3=5 |
| ≠ | diferente | 3≠5 |
| ≤ | menor ou igual | 3≤5 e 5≤5 |
| < | estritamente menor | 3<5 |
| ≥ | maior ou igual | 5≥3 |

Uma cadeia de desigualdades é um uso da transitividade: se a≤b e b≤c, então a≤c. Se uma das duas desigualdades é estrita, o resultado é estrito. Por exemplo, 8≤9<10 implica 8<10. A cadeia 16≤9<16 é impossível. Ela será o formato da contradição final do trabalho.

Antissimetria: se a≤b e b≤a, então a=b. Isso permite provar igualdades por dois limites, técnica usada em length_bin_pos.

## 1.3. Potências e logaritmos

Uma potência a^e multiplica e cópias de a; para e=0 o resultado é 1. Em particular 2^0=1, 2^1=2, 2^2=4, 2^3=8, 2^4=16.

Leis usadas:

- a^(x+y)=a^x·a^y. Exemplo: 2^7=2^3·2^4.
- Para naturais a≤b, a^e≤b^e. Exemplo: 2^3≤5^3.
- Para base 2, aumentar o expoente aumenta a potência. Se 2^e≤2^f, então e≤f.

O logaritmo é a operação que pergunta pelo expoente. log₂ 8=3 porque 2³=8. Nem sempre o resultado é inteiro. log₂ 10 está entre 3 e 4. O projeto trabalha com o **logaritmo inteiro**, a parte inteira inferior: ℓ(10)=3.

| n | Potência inferior | Próxima potência | ℓ(n) |
|---:|---:|---:|---:|
| 1 | 1 | 2 | 0 |
| 2 | 2 | 4 | 1 |
| 3 | 2 | 4 | 1 |
| 4 | 4 | 8 | 2 |
| 7 | 4 | 8 | 2 |
| 8 | 8 | 16 | 3 |
| 63 | 32 | 64 | 5 |
| 64 | 64 | 128 | 6 |
| 65 | 64 | 128 | 6 |

Para n>0:

    2^ℓ(n) ≤ n < 2^(ℓ(n)+1).

O Lean usa Nat.log2; por convenção Nat.log2 0 = 0. Isso não significa que o logaritmo real de zero exista. É uma escolha de função total em ℕ.

Duas propriedades serão essenciais:

    ℓ(2^e) = e
    a ≤ b  ⇒  ℓ(a) ≤ ℓ(b).

A segunda é monotonicidade. Se 2^e≤n, então ℓ(2^e)≤ℓ(n); portanto e≤ℓ(n). Essa é exatamente a transformação usada para limitar expoentes de fatores primos.

**Exercício.** Calcule ℓ(15), ℓ(16), ℓ(1000). Resposta: 3, 4, 9, pois 512≤1000<1024.

## 1.4. Divisibilidade

A notação a ∣ n significa que existe um natural q com n=a·q. Exemplos: 3∣12 porque 12=3·4; 5 não divide 12. Se n>0 e a∣n, então a≤n: o quociente não pode ser zero. Essa condição de positividade não é enfeite. Por exemplo, 100 divide 0, mas 100≤0 é falso.

Um primo p é um natural pelo menos 2 cujos únicos divisores positivos são 1 e p. 2,3,5,7,11 são primos; 0 e 1 não são primos.

Um composto é um natural maior que 1 com um divisor positivo não trivial. A prova usual da infinitude de Euclides considera um produto de primos mais um; não é esse o argumento formalizado no projeto.

## 1.5. Teorema Fundamental da Aritmética

Todo natural n>1 pode ser escrito como produto de potências de primos de forma única, salvo a ordem. Por exemplo:

    360 = 2·2·2·3·3·5 = 2³·3²·5¹.

Dividindo sucessivamente por 2, depois por 3 e por 5, obtém-se essa fatoração. O expoente de um primo é quantas vezes ele ocorre. O expoente dos demais é zero.

Defina F_n(p) como o expoente de p. Para n=360:

| p | 2 | 3 | 5 | 7 | 11 |
|---|---:|---:|---:|---:|---:|
| F_360(p) | 3 | 2 | 1 | 0 | 0 |

O **suporte** S_n é o conjunto dos índices onde a função não é zero: S_360={2,3,5}. A fatoração no Lean é uma função de suporte finito, de modo que não é necessário armazenar uma lista infinita de zeros.

A notação ∏ indica produto; ∑ indica soma. Assim

    n = ∏_{p∈S_n} p^F_n(p), para n>0.

Para n=1, o suporte é vazio e o produto vazio vale 1, a identidade da multiplicação. Zero é excluído da identidade.

## 1.6. Conjuntos, listas e suporte restrito

Um conjunto não possui repetições nem uma ordem escolhida. {2,3,5}={5,3,2}. Uma lista possui ordem e pode repetir elementos. [2,3,5] é diferente de [5,3,2]. O conjunto finito (Finset) no Lean permite obter uma enumeração com toList. O código usa a mesma enumeração na ida e na volta; não precisa ser crescente.

| Símbolo | Significado |
|---|---|
| p∈P | p pertence a P |
| p∉P | p não pertence a P |
| S⊆P | todo elemento de S pertence a P |
| |P| | cardinalidade, número de elementos de P |
| ∅ | conjunto vazio |

Para recuperar 360, não é necessário que P contenha todos os primos existentes. Basta que contenha 2,3,5. Por exemplo, P={2,3,5,7} fornece os expoentes [3,2,1,0] e o produto 2³·3²·5¹·7⁰=360. Os fatores adicionais valem 1. Se P={2,3}, o produto dá 72, não 360.

A inclusão S_n⊆P é a hipótese central da extensão. Ela é local: depende de n. Não pressupõe a finitude do conjunto de todos os primos.

Um número y-suave (*y-smooth*) é um inteiro positivo cujos fatores primos são ≤y. 360 é 5-suave. 420=2²·3·5·7 não é 5-suave. O conjunto P do projeto é mais geral que o conjunto dos primos até y: por exemplo, {2,7} não contém 3 nem 5. Na revisão fixada da Mathlib, smoothNumbers k usa fatores estritamente menores que k; a convenção matemática neste guia usa ≤y.

## 1.7. Binário, bits e little-endian

Um bit é 0 ou 1. Uma palavra binária é uma lista finita de bits; pode ser vazia. O tipo BinWord do projeto é List Bool, com false representando 0 e true representando 1.

No binário comum escrito da esquerda para a direita, o maior peso fica à esquerda: 110₂=6. O projeto usa a ordem inversa, little-endian, na qual o primeiro elemento tem peso 2⁰.

| Índice i | 0 | 1 | 2 | 3 |
|---|---:|---:|---:|---:|
| Peso 2^i | 1 | 2 | 4 | 8 |
| Exemplo de lista | 0 | 1 | 1 | 0 |
| Contribuição | 0 | 2 | 4 | 0 |

O valor da lista é 6. A representação canônica de 6 é [0,1,1], sem o zero redundante no final.

Se V(w) é o valor de uma palavra, então:

    V([])=0
    V(b::bs)=b+2V(bs).

O símbolo :: coloca um elemento na frente de uma lista. Observe o cálculo recursivo de [0,1,1]:

    V([0,1,1]) = 0 + 2V([1,1])
               = 0 + 2(1 + 2V([1]))
               = 0 + 2(1 + 2(1 + 2V([])))
               = 6.

O decodificador usa Nat.bit b k, que realiza 2k+b. O codificador bin usa Nat.bits; bin 0=[] por convenção. Para n>0 a representação termina em 1, e seu comprimento é ℓ(n)+1.

**Problema:** [1], [1,0], [1,0,0] têm o mesmo valor, mas são palavras diferentes. Portanto a avaliação sozinha não é invertível sobre todas as palavras.

### A sentinela

Anexe um 1 no final da lista, isto é, no lugar de peso 2^L. Defina N(w)=V(w++[1])=2^L+V(w). Para w de comprimento L, 0≤V(w)≤2^L−1. Logo

    2^L ≤ N(w) < 2^(L+1).

Consequências:

1. N(w)>0, inclusive para a palavra vazia (N([])=1).
2. ℓ(N(w))=L.
3. bin(N(w))=w++[1].
4. Remover o último bit recupera w; logo N é injetiva.

Uma função é injetiva quando entradas distintas dão saídas distintas. Aqui, se dois números N(w₁), N(w₂) são iguais, suas representações canônicas são iguais. Removendo a sentinela, w₁=w₂.

| w | V(w) | w++[1] | N(w) |
|---|---:|---|---:|
| [] | 0 | [1] | 1 |
| [1] | 1 | [1,1] | 3 |
| [1,0] | 1 | [1,0,1] | 5 |
| [1,0,0] | 1 | [1,0,0,1] | 9 |
| [0,1,0] | 2 | [0,1,0,1] | 10 |

Na matemática, o mapa de palavras de comprimento L para o intervalo [2^L,2^(L+1)−1] é uma bijeção; o código comprova a identidade de ida e volta necessária à prova. Não se afirma que a bijeção completa tenha um teorema nomeado próprio no projeto.

## 1.8. Contagem e princípio das gavetas

Uma palavra de comprimento L tem duas possibilidades em cada posição. Pelo princípio multiplicativo, existem 2^L palavras. Para L=3 são:

    000 001 010 011 100 101 110 111.

O conjunto de todas as palavras de comprimento menor que 3 inclui ε, 0, 1, 00, 01, 10, 11: sete objetos. Em geral,

    1+2+4+...+2^(L−1) = 2^L−1.

Demonstração por indução: para L=0 a soma vazia vale 0=1−1. Se a fórmula vale para L, acrescentar 2^L dá (2^L−1)+2^L=2^(L+1)−1.

O princípio das gavetas afirma que, se oito objetos forem distribuídos em sete gavetas, alguma gaveta terá mais de um objeto. Uma forma equivalente: uma função de um conjunto com sete elementos não pode cobrir oito elementos distintos. Um decodificador determinístico recebe uma fita e retorna no máximo uma saída. Assim sete fitas não conseguem produzir oito palavras diferentes. Isso independe da eficiência do decodificador.

## 1.9. Complexidade descritiva relativa

Fixe um método D de descrição. Pense nele como um interpretador: recebe uma palavra binária que funciona como programa ou fita e retorna um objeto. A complexidade de w relativa a D é

    K_D(w) = comprimento da menor fita d que D interpreta como w.

Se não há fita que produza w, o valor é ∞. O tipo ℕ∞ contém os naturais e um elemento maior que todos eles.

Exemplo inventado para estudo: um interpretador produz AAA quando recebe 0 e também quando recebe 101. Então K_D(AAA)≤1. Se a fita vazia não produz AAA, a complexidade é exatamente 1. Se uma saída não aparece em nenhuma fita, sua complexidade é infinita.

A complexidade mede comprimento, não tempo de execução, nem dificuldade de raciocinar. Um programa válido de 9 bits prova K≤9; não prova que K=9.

A versão clássica de Kolmogorov usa uma máquina universal adequada; a complexidade depende da máquina até uma constante aditiva, sob as hipóteses de invariância. Neste projeto D_P é um método especializado, fixado por P. A biblioteca utiliza ecomplexity (complexidade estendida). Não há afirmação de universalidade, de complexidade temporal, nem de uma nova cota para complexidade universal.

A lista P é informação fixa do interpretador, não parte de cada fita. Se P pudesse ser escolhido depois de observar w, o argumento sobre o mesmo método não seria válido.

### Princípio da incompressibilidade

Para um D fixo e qualquer L, existem 2^L palavras de comprimento L e apenas 2^L−1 fitas menores. Cada fita produz no máximo um objeto. Portanto existe w com |w|=L e K_D(w)≥L.

A palavra pode ter complexidade infinita. Existência não fornece necessariamente um algoritmo eficiente para encontrá-la.

Versão quantitativa: para qualquer r natural, menos de 2^r objetos possuem K_D(x)<r. Basta contar todas as fitas mais curtas que r. Se alguns programas forem inválidos ou produzirem a mesma saída, a quantidade de objetos diminui.

## 1.10. Visão matemática completa do trabalho

Fixe P, um conjunto finito de k primos. Associe w de comprimento L ao natural n=N(w). Se S_n⊆P, os expoentes e_i determinam n. Como p_i≥2 e p_i^e_i∣n:

    2^e_i ≤ p_i^e_i ≤ n
    e_i ≤ ℓ(n) = L.

Cada e_i necessita de no máximo ℓ(L)+1 bits canônicos. O código autodelimitado bar duplica os bits e acrescenta um de parada. Portanto cada expoente necessita de no máximo 2ℓ(L)+3 bits. Somando os k códigos,

    |E_P(w)| ≤ B_P(L) = k(2ℓ(L)+3).

Se S_n⊆P, a decodificação recupera w. Assim K_D_P(w)≤|E_P(w)|≤B_P(L). A contrapositiva diz que K_D_P(w)>B_P(L) implica existir um fator primo de N(w) fora de P.

Para contar palavras suaves, todas as palavras de comprimento L com suporte em P têm K≤B, logo K<B+1. Pela contagem geral:

    |S_{P,L}| < 2^(B_P(L)+1).

Por fim, para cada k pode-se escolher L com B_P(L)<L. Incompressibilidade dá w com K≥L>B. Logo existe primo fora de P. Se P contivesse todos os primos, isso seria uma contradição.

Essa é a espinha dorsal da apresentação. Os capítulos de Lean mostram como justificar cada seta sem omitir hipóteses.

## 1.11. Exercícios antes de prosseguir

1. Fatorar 84 e dar seu suporte.
2. Mostrar por que 0 precisa ser excluído em a∣n⇒a≤n.
3. Obter bin(13) em little-endian; recuperar seu valor por recursão.
4. Comparar V([0,1]) e V([0,1,0]); depois comparar N das duas.
5. Calcular ℓ(127), ℓ(128), ℓ(129).
6. Contar as palavras de comprimento 4 e as fitas estritamente menores.
7. Se K_D(w)≤12, pode-se concluir que a menor descrição tem 12 bits?
8. Explicar por que uma fita curta não basta quando ela decodifica para outra palavra.
9. Se P={2,3}, L=64, calcular B_P(L) e a cota de cardinalidade.
10. Explicar a diferença entre ter complexidade infinita para D_P e ser difícil de descrever por qualquer algoritmo.

### Gabarito comentado

1. 84=2²·3·7, suporte {2,3,7}.
2. a∣0 para todo natural a, mas a≤0 não vale para a>0.
3. [1,0,1,1], valor 1+0+4+8=13.
4. Ambas têm V=2; N=6 e N=10. O comprimento determina a potência da sentinela.
5. 6,7,7.
6. 16 palavras; 1+2+4+8=15 fitas menores.
7. Não: trata-se apenas de limite superior.
8. A complexidade de w só considera descrições que realmente produzem w.
9. B=2(2·6+3)=30; cardinalidade <2^31.
10. Infinito aqui significa ausência de descrição naquele método especializado; outro método pode descrever w facilmente.
