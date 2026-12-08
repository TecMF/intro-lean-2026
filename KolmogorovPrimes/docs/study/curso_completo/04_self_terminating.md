# 4. SelfTerminatingCode.lean — como separar códigos em uma fita

[Voltar ao índice](README.md) · [Anterior](03_basic.md) · [Próximo](05_infinitude.md)

Fonte: [SelfTerminatingCode.lean](https://github.com/gabrielrmachado/intro-lean-2026/blob/6b4fa373965134fe79ddb8159e546ea165d13f51/KolmogorovPrimes/KolmogorovPrimes/SelfTerminatingCode.lean).

## 4.1. O problema

Uma lista de naturais [1,2] em little-endian tem representações [1] e [0,1]. A concatenação 101 também representa [5,0], porque bin(5)=[1,0,1] e bin(0)=[]. Logo conhecer dois expoentes não resolve a ambiguidade. Precisamos de um código que marque o final de cada bloco sem confundir bits de dados com bits de controle.

O código bar utiliza pares "0, bit de dados" e um único 1 final na posição de controle. Não se trata de parar no primeiro 1 em qualquer lugar: o parser sempre sabe se está lendo controle ou dado.


### bar

~~~lean
def bar (s : BinWord) : BinWord :=
  match s with
  | [] => [true]
  | b :: bs => false :: b :: bar bs
~~~

Leitura do código: a função recebe s e examina sua estrutura com match. Se s=[], produz [true], ou seja, a parada. Se s=b::bs, produz false::b::bar bs. O primeiro false é a continuação, b é o dado e o restante é codificado recursivamente.

| entrada u | pares de controle e dados | parada | saída |
|---|---|---|---|
| ε | nenhum | 1 | 1 |
| 0 | 00 | 1 | 001 |
| 1 | 01 | 1 | 011 |
| 10 | 01 00 | 1 | 01001 |
| 01 | 00 01 | 1 | 00011 |
| 101 | 01 00 01 | 1 | 0100011 |

Na última linha, 01 00 01 1 forma 0100011. Em todos os casos, o primeiro bit de cada par é 0. A marca 1 final está em uma posição de controle. A palavra vazia necessita de um bit para tornar explícita a sua presença.

Não é um código ótimo. Sua vantagem é a simplicidade de definir, provar e analisar.


### length_bar

~~~lean
theorem length_bar (w: BinWord) : (bar w).length = 2 * w.length + 1 := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
    simp [bar]
    simp [ih]
    simp [Nat.mul_add]
~~~

Para u de m bits, bar u tem exatamente 2m+1 bits. Prova por indução: se u=[], 1=2·0+1; se u=b::bs, o comprimento é 2+|bar bs|=2+(2|bs|+1)=2(|bs|+1)+1.

No Lean, induction w with cria nil e cons. nil fecha por rfl. No caso cons, simp [bar] expande a definição e o comprimento do prefixo de dois elementos; simp [ih] substitui |bar bs| pela expressão indutiva; simp [Nat.mul_add] distribui a multiplicação e conclui. Os passos exatos de simplificação são resolvidos pelos lemas de simp disponíveis no ambiente.

Essa prova afirma igualdade exata, e será combinada com uma desigualdade de comprimento binário. Não é a mesma coisa que a cota de comprimento de um expoente.


### decodeBar

~~~lean
def decodeBar : BinWord → Option (BinWord × BinWord)
  | [] => none
  | true :: rest => some ([], rest)
  | [false] => none
  | false :: b :: rest =>
    match decodeBar rest with
    | none => none
    | some (w, suffix) => some (b :: w, suffix)
~~~

O tipo é BinWord → Option (BinWord × BinWord). Em caso de sucesso, some (dados,resto); em caso de erro, none.

A análise dos quatro padrões:

- []: não há marca de parada; falha.
- true :: rest: chegou ao fim do código; devolve dados vazios e preserva rest.
- [false]: há marca de continuação sem bit de dados; falha.
- false :: b :: rest: há um par válido. Chama decodeBar rest. Se falhar, propaga none. Se retornar some (w,suffix), acrescenta b ao início de w.

Faça a leitura de 01001101 (com espaços conceituais: 01 00 1 | 101). O primeiro par 01 representa 1; o segundo 00 representa 0; o próximo 1 é parada. O parser devolve some ([true,false],[true,false,true]). O 1 que aparece como dado do primeiro par não encerra a leitura.

Casos de falha: 0 (falta dado), 01 (falta parada após o dado). A fita 1 produz some ([],[]), não none. A fita 11 produz some ([],[true]); isso é válido para ler um primeiro código e deixar o segundo. decodeBar não deve consumir o sufixo.


### decodeBar_append

~~~lean
theorem decodeBar_append (w rest : BinWord) :
    decodeBar (bar w ++ rest) = some (w, rest) := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
    change decodeBar (false :: b :: (bar bs ++ rest)) =
      some (b :: bs, rest)
    simp only [decodeBar, ih]
~~~

A propriedade mais importante é para um sufixo arbitrário rest: decodificar a concatenação bar w ++ rest recupera exatamente w e rest. É mais forte que provar somente decodeBar (bar w)=some(w,[]).

Prova matemática:
- Para w=[], bar []=[1]. A leitura consome a parada e devolve ([],rest).
- Para w=b::bs, a fita começa por 0,b e depois bar bs++rest. Ler o par deixa a fita da hipótese de indução, que devolve (bs,rest). O parser acrescenta b, obtendo (b::bs,rest).

Código:
1. induction w with: faz indução em w mantendo rest arbitrário no enunciado. No caso nil, rfl reduz as definições.
2. No caso cons, ih é decodeBar (bar bs ++ rest)=some(bs,rest). A tática change mostra a fita expandida: false::b::(bar bs++rest). Essa igualdade de formas é definicional.
3. simp only [decodeBar, ih] abre a equação recursiva, substitui o resultado da chamada recursiva por some(bs,rest) e reduz o match para a ramificação de sucesso.

Esse teorema garante que uma sequência de códigos pode ser lida um a um. Ele também implica que dois códigos bar de palavras diferentes não podem ser prefixos próprios um do outro: se bar u fosse prefixo de bar v, o mesmo parser teria dois resultados incompatíveis, a menos que u=v e o sufixo fosse vazio. Essa observação é uma consequência matemática explicativa, não um teorema nomeado adicional neste arquivo.

## 4.2. Exercícios práticos

~~~lean
import KolmogorovPrimes.SelfTerminatingCode
open KolmogorovPrimes
#eval bar []
#eval bar [true, false, true]
#eval decodeBar [false, true, false, false, true, true, false, true]
#eval decodeBar [false, true]
#eval decodeBar [true, true]
~~~

Resultados esperados: [true]; [false,true,false,false,false,true,true]; some ([true,false],[true,false,true]); none; some ([],[true]).

1. Codifique [0,0,1]; depois decodifique manualmente.
2. Mostre o motivo pelo qual 010 não é uma fita completa para decodeBar.
3. Dê um caso em que decodeBar devolve sucesso, mas ainda resta uma fita não vazia.
4. Prove length_bar por indução sem Lean.
5. Reescreva decodeBar_append usando a ideia de prefixo e cauda, sem copiar o corpo.
6. Por que não basta fazer um parser que pare no primeiro bit 1?

Gabarito: (1) 00 00 01 1 = 0000011. (2) 01 é um par; sobra 0 sem dado. (3) 11. (4) base 1; passo soma 2. (5) caso vazio consome 1; caso cons consome 0 e dado, e chama ih. (6) 1 pode ser dado.

**Checkpoint oral:** explique o código com o exemplo [1,0] → 01001, mostrando por que o sufixo é preservado. Se isso estiver claro, o próximo módulo será muito mais fácil.
