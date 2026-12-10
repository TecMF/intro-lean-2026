# 3. Basic.lean — da palavra binária à incompressibilidade

[Voltar ao índice](README.md) · [Anterior](02_lean_e_logica.md) · [Próximo](04_self_terminating.md)

Fonte: [Basic.lean na revisão estudada](https://github.com/gabrielrmachado/intro-lean-2026/blob/6b4fa373965134fe79ddb8159e546ea165d13f51/KolmogorovPrimes/KolmogorovPrimes/Basic.lean). Os blocos deste capítulo reproduzem as declarações do arquivo, inclusive seus comentários quando presentes. As explicações e exercícios são adicionais. Não é necessário decorar os comentários; compreenda as metas.

O módulo importa a teoria de descrição e incompressibilidade da Complexitylib, além de bits, tamanho e contagem de primos da Mathlib. O namespace KolmogorovPrimes separa as declarações do projeto. Os comandos open Cslib e open Cslib.Kolmogorov permitem escrever DescriptionMethod sem o nome completo.

## 3.1. A representação e a inversão


### BinWord

~~~lean
abbrev BinWord := List Bool
~~~

**Leitura.** abbrev cria um nome transparente para um tipo existente; BinWord não é um novo tipo com construtor próprio. Uma palavra é uma lista arbitrária de valores Bool. true e false são bits; não são provas de proposições. A ordem little-endian é uma convenção das funções seguintes, não uma propriedade do tipo List Bool.

Exemplo: [true,false,true] representa os pesos 1,2,4; o valor é 5. [true,false] é uma palavra válida, embora não seja a representação canônica de 1.


### bin

~~~lean
def bin (n : ℕ) : BinWord :=
  Nat.bits n
~~~

A função Nat.bits já pertence à Mathlib/Lean. O projeto a reaproveita para obter uma representação canônica little-endian. O argumento n é um natural; a saída é BinWord. Por convenção bin 0=[]. Para n>0 o último bit é true.

Experimente #eval bin 6; o esperado é [false,true,true]. Observe que bin 1=[true], não [true,false].


### decodeBin

~~~lean
def decodeBin : BinWord → ℕ
  | [] => 0
  | b :: bs => Nat.bit b (decodeBin bs)
~~~

A assinatura especifica uma função de BinWord para ℕ. O padrão [] retorna 0. O padrão b::bs separa a cabeça e a cauda. Nat.bit b k representa 2k mais o valor do bit b. Portanto a função implementa V(b::bs)=2V(bs)+b.

Para [false,true,true], a expansão é Nat.bit false (Nat.bit true (Nat.bit true 0)) = 2·(2·(2·0+1)+1)=6. A recursão opera na cauda, menor que a entrada original.

O decodificador aceita qualquer lista, inclusive zeros redundantes. Isso explica por que não se pode demonstrar bin (decodeBin w)=w para todo w: contraexemplo w=[false] retorna 0 e bin 0=[].


### decodeBin_bin

~~~lean
theorem decodeBin_bin (n : ℕ) : decodeBin (bin n) = n := by
  unfold bin
  -- `Nat.binaryRec'` already excludes the degenerate case `Nat.bit false 0 = 0`,
  -- providing the hypothesis `k = 0 → b = true` required by `Nat.bits_append_bit`.
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b k h ih => rw [Nat.bits_append_bit k b h, decodeBin, ih]
~~~

**Enunciado:** converter n para binário e avaliá-lo de volta recupera n. É uma propriedade em um sentido, não as duas direções.

Prova matemática: n=0 tem representação vazia, logo é recuperado. Para n=2k+b, a representação canônica é b seguida pelos bits de k, desde que não seja o caso redundante n=0. Pela hipótese de indução, a cauda recupera k. A avaliação da cabeça calcula 2k+b.

**Leitura do Lean:**

1. unfold bin substitui bin n por Nat.bits n. Meta: decodeBin (Nat.bits n)=n.
2. induction n using Nat.binaryRec' usa uma indução por estrutura binária, diferente de acrescentar 1 ao número. Há o caso zero e o caso de um bit b seguido pelo natural k.
3. | zero => rfl: Nat.bits 0 e decodeBin [] reduzem a zero.
4. | bit b k h ih: b é o bit, k é o restante do número, h é a condição que exclui a representação redundante (se k=0, b=true), ih prova a inversão para k.
5. Nat.bits_append_bit k b h reescreve os bits do número Nat.bit b k como b :: Nat.bits k.
6. decodeBin expande a equação recursiva, produzindo Nat.bit b (decodeBin (Nat.bits k)).
7. ih substitui a avaliação da cauda por k; a meta vira Nat.bit b k = Nat.bit b k.

Repare: o lema bibliotecário não prova a corretude de decodeBin, que foi definida no projeto. Ele fornece a relação entre bits e a construção binária necessária para a prova.


### length_bin_zero

~~~lean
@[simp]
theorem length_bin_zero : (bin 0).length = 0 :=
  rfl
~~~

O atributo @[simp] cadastra o resultado como regra de simplificação. Se n=0, a representação é vazia e seu comprimento é 0. A prova rfl funciona porque as definições se reduzem à mesma expressão. Esse resultado será usado quando uma hipótese diz que uma lista não vazia é igual a bin 0.


### length_bin_pos

~~~lean
theorem length_bin_pos (n : ℕ) (hn : n ≠ 0) :
    (bin n).length = Nat.log2 n + 1 := by
  -- `|bin n| = Nat.size n`, and `Nat.size n` is the unique `s` such that `2^(s-1) ≤ n < 2^s`.
  rw [bin, Nat.size_eq_bits_len]
  exact le_antisymm (Nat.size_le.mpr Nat.lt_log2_self)
    (Nat.lt_size.mpr (Nat.log2_self_le hn))
~~~

**Enunciado:** se n≠0, a representação canônica possui exatamente ℓ(n)+1 bits. Para 8, ℓ(8)=3 e bin 8=[0,0,0,1] tem comprimento 4.

Matematicamente, um natural positivo de s bits satisfaz 2^(s−1)≤n<2^s. Comparando com 2^ℓ(n)≤n<2^(ℓ(n)+1), conclui-se s=ℓ(n)+1.

**Código:** o primeiro rw expande bin e usa Nat.size_eq_bits_len para trocar a medida de comprimento pela função Nat.size. A meta se torna Nat.size n = Nat.log2 n + 1. Em seguida le_antisymm exige os dois limites:

- Nat.size n ≤ Nat.log2 n + 1: Nat.size_le.mpr Nat.lt_log2_self usa n<2^(log₂ n+1).
- Nat.log2 n + 1 ≤ Nat.size n: Nat.lt_size.mpr (Nat.log2_self_le hn) usa 2^log₂ n≤n, obtendo a desigualdade estrita log₂ n<size n, equivalente à anterior em ℕ.

A segunda etapa necessita da hipótese hn de que n é positivo. A diferença entre Nat.size e Nat.log2 é um bit para n>0, mas não para zero.


### length_bin_le

~~~lean
theorem length_bin_le (n : ℕ) : (bin n).length ≤ Nat.log2 n + 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · exact (length_bin_pos n hn).le
~~~

**Enunciado:** |bin n|≤ℓ(n)+1 para todo natural n, inclusive zero. Essa é a versão que permite lidar com expoentes iguais a zero.

rcases eq_or_ne n 0 with rfl | hn divide os casos n=0 e n≠0. No primeiro, rfl no padrão substitui n por 0; simp reduz a desigualdade para 0≤1. No segundo, length_bin_pos n hn fornece a igualdade exata; .le transforma igualdade em ≤.

Por que não usar apenas a igualdade do teorema anterior? Porque e=0 ocorre quando um primo da lista não divide n. O caso zero precisa ser tratado sem hipóteses adicionais.


### wordToNat

~~~lean
def wordToNat (w : BinWord) : ℕ :=
  decodeBin (w ++ [true])
~~~

Anexa [true] à direita da lista antes de avaliar. Isso coloca o 1 no lugar de peso 2^L. Em matemática N(w)=2^L+V(w). A função é computável; não faz fatoração ainda.

Exemplo w=[true,false,false]: V=1, L=3; N=9. A palavra com sentinela [true,false,false,true] é canônica. A sentinela acrescentada é o bit mais significativo e garante a preservação dos zeros que antes seriam eliminados.


### bin_wordToNat

~~~lean
theorem bin_wordToNat (w : BinWord) :
    bin (wordToNat w) = w ++ [true] := by
  unfold wordToNat
  induction w with
  | nil =>
    decide
  | cons b bs ih =>
    change bin (Nat.bit b (decodeBin (bs ++ [true]))) =
      b :: (bs ++ [true])

    -- A zero-valued tail would contradict the induction hypothesis: its
    -- canonical encoding would be empty, but `bs ++ [true]` is nonempty.
    have hk : decodeBin (bs ++ [true]) ≠ 0 := by
      intro h
      rw [h] at ih
      have hlen := congrArg List.length ih
      simp only [length_bin_zero, List.length_append,
        List.length_cons, List.length_nil] at hlen
      omega

    unfold bin at ih ⊢
    rw [Nat.bits_append_bit _ _ (fun h => (hk h).elim), ih]
~~~

**Meta:** para toda palavra w, bin (N(w)) = w++[true]. Essa é a identidade que garante a recuperação de todos os bits, inclusive zeros.

Prova por indução sobre w. Caso vazio: N([])=1 e bin 1=[true]. Caso b::bs: pela hipótese de indução, os bits de N(bs) são bs++[true]. Como essa lista não é vazia, N(bs) não é zero. Logo o lema de construção binária permite acrescentar b à frente.

**Acompanhe as metas:**

1. unfold wordToNat: meta bin (decodeBin (w++[true]))=w++[true].
2. induction w with nil/cons: divide por lista vazia ou cabeça b e cauda bs. No caso nil, decide calcula a igualdade concreta.
3. No caso cons, ih afirma bin (decodeBin (bs++[true]))=bs++[true]. change torna explícita a expansão de ++ e decodeBin no caso cons; não introduz uma hipótese. A meta é bin (Nat.bit b (decodeBin (bs++[true])))=b::(bs++[true]).
4. have hk ... ≠ 0 := by: abre uma prova auxiliar necessária para usar Nat.bits_append_bit.
5. intro h: para provar uma negação, supõe que decodeBin (bs++[true])=0. rw [h] at ih torna ih uma igualdade entre bin 0 e a lista bs++[true].
6. congrArg List.length ih aplica comprimento aos dois lados. Agora a igualdade é 0=bs.length+1 após simplificação com length_bin_zero, length_append, length_cons e length_nil.
7. omega fecha False, pois um natural mais 1 não é zero. A meta hk está demonstrada.
8. unfold bin at ih ⊢ abre a definição tanto na hipótese de indução quanto na meta (⊢ indica a meta). O lema Nat.bits_append_bit exige uma prova da condição "se a cauda vale zero, o bit é true". fun h => (hk h).elim recebe h contradizendo hk e, de False, produz a proposição exigida. Não é preciso que b seja true, pois a cauda já é não nula.
9. rw [Nat.bits_append_bit _ _ ..., ih] reescreve a representação binária e recupera a cauda via ih. Ambos os lados tornam-se iguais.

**Exercício de reconstrução:** cubra o código e explique por que a prova precisa de hk. Sem ela, o lema de representação binária não pode ser usado arbitrariamente: acrescentar zero a uma representação vazia geraria uma forma não canônica.


### wordToNat_ne_zero

~~~lean
theorem wordToNat_ne_zero (w : BinWord) :
    wordToNat w ≠ 0 := by
  intro h
  have hw := bin_wordToNat w
  rw [h] at hw
  have hlen := congrArg List.length hw
  simp only [length_bin_zero, List.length_append,
    List.length_cons, List.length_nil] at hlen
  omega
~~~

A positividade permite usar fatoração e o comprimento binário de números não nulos. A prova assume h : wordToNat w = 0. hw é a identidade anterior; rw [h] at hw torna hw : bin 0 = w ++ [true]. Aplicar List.length por congrArg, simplificar e usar omega produz 0=w.length+1, impossível.

Note que intro h não assume indevidamente o objetivo. O objetivo wordToNat w ≠ 0 é uma função que recebe uma prova de igualdade com 0 e retorna False.


### log2_wordToNat

~~~lean
theorem log2_wordToNat (w : BinWord) :
    Nat.log2 (wordToNat w) = w.length := by
  have h := congrArg List.length (bin_wordToNat w)

  rw [length_bin_pos _ (wordToNat_ne_zero w)] at h

  simp only [List.length_append, List.length_cons,
    List.length_nil] at h

  omega
~~~

**Objetivo:** ℓ(N(w))=|w|. Pela identidade bin(N(w))=w++[1], os comprimentos são iguais. O lado esquerdo tem ℓ(N(w))+1, pois N(w)>0; o direito tem L+1. Cancelar 1 dá a igualdade.

have h := congrArg List.length (bin_wordToNat w) cria a igualdade dos comprimentos. rw [length_bin_pos _ (wordToNat_ne_zero w)] at h usa o teorema de comprimento; o sublinhado pede ao elaborador que infira o número. simp only expande o comprimento da concatenação e da lista unitária. omega resolve a igualdade aritmética restante.

Essa igualdade será aplicada dentro de um logaritmo: ℓ(ℓ(N(w)))=ℓ(|w|). É por isso que a cota final depende do comprimento L, e não do valor exponencial N(w).


### exists_incompressible_word

~~~lean
theorem exists_incompressible_word (M : DescriptionMethod BinWord) (m : ℕ) :
    ∃ w : BinWord, w.length = m ∧ (m : ℕ∞) ≤ M.ecomplexity w :=
  M.exists_length_eq_le_ecomplexity m
~~~

O argumento M é um método de descrição de BinWord; m é o comprimento desejado. A conclusão fornece um testemunho w, a prova de que w.length=m e a prova de que a complexidade estendida de w é pelo menos m.

O corpo é uma aplicação direta de um teorema da Complexitylib, não uma nova demonstração do princípio geral. A declaração especializa e torna explícito o tipo da palavra. A teoria por trás do lema foi explicada no capítulo 1 e será aberta em detalhe no capítulo 6.

A coerção (m : ℕ∞) é necessária para comparar o comprimento com ecomplexity. Não há suposição de que a palavra tenha descrição finita. O método é um argumento fixo, anterior à escolha do testemunho.

## 3.2. Laboratório de execução e compreensão

~~~lean
import KolmogorovPrimes.Basic
open KolmogorovPrimes
#eval bin 0
#eval bin 13
#eval decodeBin [true, false, true, true]
#eval wordToNat [true, false, false]
#eval bin (wordToNat [true, false, false])
#eval Nat.log2 (wordToNat [true, false, false])
~~~

Resultados esperados: [], [true,false,true,true], 13, 9, [true,false,false,true], 3. Estes comandos são sugestões de estudo, não resultados de execução nesta conversa.

1. Explique a diferença entre decodeBin_bin e bin_wordToNat.
2. Reconstrua no papel o caso cons da prova bin_wordToNat.
3. Por que não se pode retirar a hipótese hn de length_bin_pos?
4. Por que a palavra vazia não produz zero em wordToNat?
5. Use a identidade dos comprimentos para demonstrar log2_wordToNat sem código.

Gabarito: (1) primeira recupera natural a partir de representação canônica; segunda preserva palavra arbitrária com sentinela. (2) ih recupera cauda; não nulidade permite o lema de bits; recuperação por reescrita. (3) bin 0 tem comprimento zero e log2 0+1=1. (4) a sentinela vale 1. (5) ℓ(N)+1=L+1 e cancelamento.

**Checkpoint oral:** explique em até 90 segundos o problema dos zeros redundantes, a sentinela e a razão de ℓ(N(w))=L.
