# 5. InfinitudePrimes.lean — da fatoração à prova original

[Voltar ao índice](README.md) · [Anterior](04_self_terminating.md) · [Próximo](06_smooth_number_complexity.md)

Fonte: [InfinitudePrimes.lean](https://github.com/gabrielrmachado/intro-lean-2026/blob/6b4fa373965134fe79ddb8159e546ea165d13f51/KolmogorovPrimes/KolmogorovPrimes/InfinitudePrimes.lean). Este é o núcleo original do projeto. A ordem abaixo é a ordem das declarações do arquivo. Cada bloco reproduz o código e é seguido da leitura matemática e das táticas.

## 5.1. Extração e reconstrução dos expoentes

### extractExponents

~~~lean
def extractExponents (ps : List ℕ) (n : ℕ) : List ℕ :=
  ps.map (fun p => n.factorization p)
~~~

**Objetivo computacional:** para uma lista ps de números e um natural n, gerar a lista de expoentes na mesma ordem de ps. Não se descartam expoentes nulos.

A expressão ps.map (fun p => n.factorization p) aplica a função de expoente a cada entrada. Por exemplo, ps=[2,3,5,7] e n=360 produzem [3,2,1,0]. Para ps=[5,2], a saída é [1,3], não [3,1]. A função não exige primalidade nem ausência de repetições em sua assinatura; as provas posteriores impõem as hipóteses adequadas.

Nat.factorization é um resultado/objeto computacional da biblioteca. A contribuição não consiste em implementar um novo algoritmo de fatoração.

### length_extractExponents

~~~lean
theorem length_extractExponents (ps : List ℕ) (n : ℕ) :
    (extractExponents ps n).length = ps.length := by
  simp [extractExponents]
~~~

**Meta:** a lista de expoentes tem exatamente a quantidade de entradas de ps. map substitui cada elemento por um valor, sem alterar o número de posições. simp [extractExponents] abre a definição e aplica as regras de comprimento de List.map. Não se está provando que cada expoente é positivo: o zero também ocupa uma posição.

Esse resultado será utilizado duas vezes: para informar quantos códigos o parser deve ler e para transformar o comprimento da lista de expoentes na quantidade k de primos.

### reconstructFromExponents

~~~lean
def reconstructFromExponents : List ℕ → List ℕ → ℕ
  | [], [] => 1
  | p :: ps, e :: es =>
    p ^ e * reconstructFromExponents ps es
  | _, _ => 0
~~~

A função recebe duas listas. No primeiro padrão, ambas vazias, retorna 1. No segundo, p::ps e e::es, calcula p^e e multiplica pela reconstrução das caudas. Nos demais padrões, os comprimentos não coincidem, e retorna 0.

Exemplo:

    reconstruct [2,3,5] [3,0,1]
      = 2³ · reconstruct [3,5] [0,1]
      = 8 · 3⁰ · reconstruct [5] [1]
      = 8 · 1 · 5¹ · reconstruct [] []
      = 40.

Retornar 0 para listas incompatíveis torna a função total; a prova de correção não segue essa ramificação, pois extractExponents preserva comprimento. O caso vazio vale 1, não 0, porque é o produto vazio.

### reconstruct_extract_eq_prod

~~~lean
theorem reconstruct_extract_eq_prod
    (ps : List ℕ) (n : ℕ) :
    reconstructFromExponents ps (extractExponents ps n) =
      (ps.map (fun p => p ^ n.factorization p)).prod := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change
      p ^ n.factorization p *
        reconstructFromExponents ps (extractExponents ps n) =
      p ^ n.factorization p *
        (ps.map (fun q => q ^ n.factorization q)).prod
    rw [ih]
~~~

**Meta:** o produto calculado recursivamente é igual ao produto da lista de potências. Em notação matemática:

    R_ps(X_ps(n)) = ∏_{p na lista ps} p^F_n(p).

Ainda não se afirma que o produto seja n. Se ps não contiver os fatores necessários, o produto pode estar incompleto; se repetir primos, pode contá-los duas vezes.

Prova por indução em ps:
- Lista vazia: os dois lados são 1.
- p::ps: os dois lados começam por p^F_n(p) multiplicado pelo produto associado à cauda. A hipótese indutiva iguala os fatores restantes.

No Lean, change torna explícita a expansão de extractExponents, List.map, List.prod e reconstructFromExponents no caso cons. A meta tem a forma p^e·A=p^e·B. ih afirma A=B. rw [ih] substitui o lado recursivo pelo produto da cauda e conclui.

Esse lema separa a correção da recursão (uma propriedade de listas) da propriedade aritmética de recuperação de n.

### reconstruct_extract_eq_self

~~~lean
theorem reconstruct_extract_eq_self
    (P : Finset ℕ) (n : ℕ)
    (hn : n ≠ 0)
    (h_all : ∀ p : ℕ, Nat.Prime p → p ∈ P) :
    reconstructFromExponents P.toList
      (extractExponents P.toList n) = n := by

  rw [reconstruct_extract_eq_prod]
  rw [Finset.prod_map_toList]

  have h_subset : n.factorization.support ⊆ P := by
    intro p hp
    rw [Nat.support_factorization] at hp
    exact h_all p (Nat.prime_of_mem_primeFactors hp)

  have h_prod :
      n.factorization.support.prod
        (fun p => p ^ n.factorization p) =
      P.prod (fun p => p ^ n.factorization p) := by
    apply Finset.prod_subset h_subset
    intro p hp hnot
    have hz : n.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp hnot
    simp [hz]

  rw [← h_prod]
  exact Nat.prod_factorization_pow_eq_self hn
~~~

**Hipóteses:** P é um conjunto finito, n≠0, e h_all afirma que qualquer primo pertence a P. Esta última hipótese é usada na prova original por absurdo. O novo módulo irá enfraquecê-la. A função de reconstrução não exige que cada elemento de P seja primo: elementos extras fora do suporte têm expoente zero.

Prova matemática:
1. Pelo lema anterior, a reconstrução é um produto de potências da lista P.toList.
2. Como Finset não tem duplicatas, esse produto é o mesmo produto indexado pelo conjunto P.
3. Todo elemento do suporte S_n é um primo. Por h_all, S_n⊆P.
4. Os fatores indexados por P\S_n têm expoente zero. Acrescentá-los ao produto sobre S_n não altera o valor.
5. O Teorema Fundamental da Aritmética dá o produto sobre S_n igual a n.

**Passo a passo no Lean:**

- rw [reconstruct_extract_eq_prod] troca o algoritmo recursivo por uma expressão com List.prod.
- rw [Finset.prod_map_toList] transfere o produto da lista para P.prod.
- have h_subset : ... ⊆ P := by abre a meta de inclusão. intro p hp recebe um elemento do suporte.
- rw [Nat.support_factorization] at hp muda a hipótese para pertinência em n.primeFactors. Nat.prime_of_mem_primeFactors hp fornece uma prova de primalidade. h_all p aplica a hipótese global, produzindo p∈P.
- have h_prod declara a igualdade do produto no suporte com o produto em P. apply Finset.prod_subset h_subset usa a inclusão, deixando a obrigação de que os fatores adicionais sejam iguais a 1.
- intro p hp hnot recebe p∈P e p fora do suporte. Finsupp.notMem_support_iff.mp hnot produz hz : n.factorization p = 0.
- simp [hz] calcula p^0=1.
- rw [← h_prod] reescreve o produto em P para o produto no suporte. A seta indica a direção inversa.
- exact Nat.prod_factorization_pow_eq_self hn conclui com o resultado de fatoração da Mathlib.

**Ponto crucial para a extensão:** observe que h_all só é utilizado na prova de h_subset. Se a inclusão for fornecida diretamente, toda a parte restante da prova continua válida. Essa é a razão matemática pela qual a generalização foi simples.

## 5.2. Limite de expoentes e tamanho de um código

### exponent_le_log2_of_pow_dvd

~~~lean
theorem exponent_le_log2_of_pow_dvd {n p e : ℕ} (hn : n ≠ 0) (hp : 2 ≤ p) (h_dvd : p ^ e ∣ n) :
    e ≤ Nat.log2 n := by
  -- 1) Since `p^e ∣ n` and `n > 0`, we have `p^e ≤ n`.
  have h_pe_le_n : p ^ e ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h_dvd
  -- 2) Since `2 ≤ p`, monotonicity of exponentiation gives `2^e ≤ p^e`.
  have h_2e_le_pe : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp e
  -- 3) By transitivity, `2^e ≤ n`.
  have h_2e_le_n : 2 ^ e ≤ n := le_trans h_2e_le_pe h_pe_le_n
  -- 4) Apply monotonicity of `log₂` and simplify `log₂(2^e) = e`.
  have h_mono : Nat.log2 (2 ^ e) ≤ Nat.log2 n := by
    simpa only [Nat.log2_eq_log_two] using Nat.log_mono_right h_2e_le_n
  have h_pow_log : Nat.log2 (2 ^ e) = e := by
    rw [Nat.log2_eq_log_two, Nat.log_pow (by decide)]
  rw [h_pow_log] at h_mono
  exact h_mono
~~~

**Enunciado:** se n≠0, 2≤p e p^e divide n, então e≤Nat.log2 n. Não é necessário supor que p seja primo neste lema. A primalidade será usada para obter as hipóteses em outro lema.

Exemplo: 3⁴=81 divide 162. Temos 2⁴=16≤81≤162, portanto 4≤ℓ(162)=7.

**Prova matemática:**

    n>0 e p^e∣n ⇒ p^e≤n.
    2≤p ⇒ 2^e≤p^e.
    Portanto 2^e≤n.
    Monotonicidade de ℓ: ℓ(2^e)≤ℓ(n).
    ℓ(2^e)=e.

**Código linha a linha:**
- Nat.pos_of_ne_zero hn converte n≠0 em 0<n.
- Nat.le_of_dvd ... h_dvd usa divisibilidade e positividade; retorna h_pe_le_n.
- Nat.pow_le_pow_left hp e usa monotonicidade da potência na base; retorna h_2e_le_pe.
- le_trans combina as duas desigualdades.
- Nat.log_mono_right h_2e_le_n fornece a monotonicidade do logaritmo geral. simpa only [Nat.log2_eq_log_two] adapta a expressão a Nat.log2.
- h_pow_log é a identidade ℓ(2^e)=e. rw muda log2 para log de base 2 e Nat.log_pow aplica a regra do logaritmo de potência. by decide prova a condição numérica da base.
- rw [h_pow_log] at h_mono substitui o lado esquerdo por e; exact h_mono entrega exatamente e≤ℓ(n).

O uso de {n p e : ℕ} indica argumentos implícitos: o elaborador pode inferi-los a partir das hipóteses.

### extractExponents_bound

~~~lean
theorem extractExponents_bound
    (ps : List ℕ) (n : ℕ)
    (hn : n ≠ 0)
    (h_primes : ∀ p ∈ ps, Nat.Prime p) :
    ∀ e ∈ extractExponents ps n, e ≤ Nat.log2 n := by

  intro e he
  unfold extractExponents at he
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
  have hprime : Nat.Prime p := h_primes p hp
  have h_dvd : p ^ n.factorization p ∣ n :=
    (hprime.pow_dvd_iff_le_factorization hn).mpr (le_refl _)
  exact exponent_le_log2_of_pow_dvd
    hn hprime.two_le h_dvd
~~~

A conclusão é universal: para todo e que aparece na lista extraída, e≤ℓ(n). h_primes garante que cada entrada da lista ps é primo, mesmo que seu expoente seja zero.

1. intro e he escolhe um expoente arbitrário da lista.
2. unfold extractExponents at he revela que e pertence a um List.map.
3. List.mem_map.mp he transforma isso numa existência: há p∈ps cujo expoente é e. obtain ⟨p,hp,rfl⟩ extrai p e a pertinência; o padrão rfl substitui e pelo valor correspondente.
4. h_primes p hp fornece hprime : Nat.Prime p.
5. hprime.pow_dvd_iff_le_factorization hn expressa a equivalência entre p^a∣n e a≤n.factorization p. Usando .mpr e le_refl _, com a=F_n(p), obtemos p^F_n(p)∣n.
6. hprime.two_le fornece 2≤p. Aplica-se exponent_le_log2_of_pow_dvd.

A diferença em relação ao lema anterior é o nível de abstração: aquele limita um expoente de uma potência divisora; este limita todos os expoentes que a função extractExponents efetivamente retorna.

### length_bar_bin_exponent_le

~~~lean
theorem length_bar_bin_exponent_le {n e : ℕ} (he : e ≤ Nat.log2 n) :
    (bar (bin e)).length ≤ 2 * Nat.log2 (Nat.log2 n) + 3 := by
  -- 1) By `length_bar`, `|bar (bin e)| = 2 * |bin e| + 1`.
  rw [length_bar]
  -- 2) By `length_bin_le`, `|bin e| ≤ log₂ e + 1`.
  have h_bin : (bin e).length ≤ Nat.log2 e + 1 := length_bin_le e
  -- 3) By monotonicity of `log₂`, `e ≤ log₂ n` implies `log₂ e ≤ log₂ (log₂ n)`.
  have h_log_mono : Nat.log2 e ≤ Nat.log2 (Nat.log2 n) := by
    simpa only [Nat.log2_eq_log_two] using Nat.log_mono_right he
  -- 4) Combine linear inequalities: `2 * (log₂(log₂ n) + 1) + 1 = 2 * log₂(log₂ n) + 3`.
  omega
~~~

Suponha e≤ℓ(n). Como bin e tem comprimento ≤ℓ(e)+1 e bar duplica os bits e acrescenta 1,

    |bar(bin e)| = 2|bin e|+1
                ≤ 2(ℓ(e)+1)+1
                = 2ℓ(e)+3
                ≤ 2ℓ(ℓ(n))+3.

A última desigualdade decorre de monotonicidade do logaritmo. Isso vale também para e=0, apesar da cota superestimar o tamanho efetivo.

No Lean:
- rw [length_bar] converte o comprimento de bar em uma expressão aritmética.
- h_bin é o limite zero-inclusivo de Basic.
- h_log_mono usa a hipótese he e Nat.log_mono_right, reescrevendo para log2.
- omega combina essas desigualdades lineares (os logaritmos são tratados como valores na aritmética, e as relações entre eles já foram provadas).

Não se exige que omega prove propriedades de logaritmo por conta própria. Essas propriedades estão nas hipóteses estabelecidas.

## 5.3. Codificação e decodificação da lista de expoentes

### encodeExponents

~~~lean
def encodeExponents : List ℕ → BinWord
  | [] => []
  | e :: es => bar (bin e) ++ encodeExponents es
~~~

A função recursiva recebe uma lista de naturais. Para [], retorna a fita vazia: não existem entradas para codificar. Para e::es, codifica e em binário canônico, aplica bar e concatena o restante.

Exemplo [3,0,1]:
- bin 3=[1,1], bar=01011 (5 bits);
- bin 0=[], bar=1 (1 bit);
- bin 1=[1], bar=011 (3 bits).
Fita 01011 1 011, ou 010111011 sem espaços. Observe que a lista vazia de expoentes tem código vazio, mas a lista [0] tem código 1. As duas situações precisam permanecer diferentes.

### decodeExponents

~~~lean
def decodeExponents : ℕ → BinWord → Option (List ℕ × BinWord)
  | 0, tape => some ([], tape)
  | k + 1, tape =>
    match decodeBar tape with
    | none => none
    | some (bits, rest) =>
      match decodeExponents k rest with
      | none => none
      | some (es, suffix) =>
        some (decodeBin bits :: es, suffix)
~~~

O primeiro argumento é quantos expoentes serão lidos, não quantos bits. A saída é Option (List ℕ × BinWord). O caso 0 retorna some([],tape), preservando toda a fita. No caso k+1, há dois matches:

1. decodeBar tape lê um código. Se none, falha.
2. Se some(bits,rest), chama decodeExponents k rest.
3. Se a segunda leitura falhar, propaga none.
4. Se some(es,suffix), converte bits em natural via decodeBin e acrescenta esse expoente à lista de resultados.

Faça decodeExponents 3 na fita 010111011:
- decodeBar consome 01011 e devolve [1,1], sobrando 1011.
- decodeExponents 2 chama decodeBar sobre 1011: parada 1 devolve [], sobrando 011.
- decodeExponents 1 lê 011: dados [1], sufixo [].
- decodeExponents 0 [] devolve ([],[]).
- As chamadas retornam [1], depois [0,1], depois [3,0,1].

Se houver mais bits do que os necessários, decodeExponents pode retornar sucesso com sufixo não vazio. O chamador decodePrimeWord exige sufixo vazio. O parser não exige que todos os códigos representem binários canônicos: a corretude é demonstrada para as fitas produzidas pelo encoder.

### decodeExponents_encode

~~~lean
theorem decodeExponents_encode (es : List ℕ) (rest : BinWord) :
      decodeExponents es.length (encodeExponents es ++ rest) =
      some (es, rest) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change
      decodeExponents (es.length + 1)
        ((bar (bin e) ++ encodeExponents es) ++ rest) =
        some (e :: es, rest)
    rw [List.append_assoc]
    simp only [
      decodeExponents,
      decodeBar_append,
      decodeBin_bin,
      ih
    ]
~~~

**Meta:** para qualquer lista es e sufixo rest, decodificar exatamente es.length expoentes de encodeExponents es ++ rest recupera some(es,rest).

A prova é por indução na lista de expoentes:
- Base: es=[]; encodeExponents []=[]; quantidade de entradas zero; saída ([],rest).
- Passo: es=e::es'. O primeiro código bar(bin e) é recuperado por decodeBar_append; decodeBin_bin recupera e. O parser recursivo recebe encodeExponents es' ++ rest, recuperado pela hipótese de indução. O resultado é (e::es',rest).

**Código:** change expande o comprimento e a concatenação da lista cons. A expressão está inicialmente agrupada como (bar(bin e)++encodeExponents es)++rest. rw [List.append_assoc] transforma para bar(bin e)++(encodeExponents es++rest). Essa associação é necessária para o lema de sufixo identificar exatamente o restante.

simp only aplica a equação de decodeExponents, decodeBar_append, decodeBin_bin e ih. O match interno é reduzido para some e a lista é reconstruída. Não há tentativa de descobrir limites por heurística: os limites são recuperáveis por uma propriedade provada.

### length_encodeExponents_le

~~~lean
theorem length_encodeExponents_le (n : ℕ) (es : List ℕ)
    (h_bounds : ∀ e ∈ es, e ≤ Nat.log2 n) :
    (encodeExponents es).length ≤ es.length * (2 * Nat.log2 (Nat.log2 n) + 3) := by
  induction es with
  | nil =>
    -- Base case: empty list `[]` has encoded length 0.
    simp [encodeExponents]
  | cons e tail ih =>
    -- Inductive step: `encodeExponents (e :: tail) = bar (bin e) ++ encodeExponents tail`.
    simp only [encodeExponents, List.length_append, List.length_cons]
    -- 1) Bound the head exponent `e` using `length_bar_bin_exponent_le`:
    have he_le : e ≤ Nat.log2 n := h_bounds e List.mem_cons_self
    have h_head := length_bar_bin_exponent_le he_le
    -- 2) Bound the tail exponents using the Induction Hypothesis `ih`:
    have h_tail_bounds : ∀ x ∈ tail, x ≤ Nat.log2 n :=
      fun x hx => h_bounds x (List.mem_cons_of_mem e hx)
    have h_tail := ih h_tail_bounds
    -- 3) Distributive arithmetic: `|head| + |tail| ≤ B + tail.length * B = (tail.length + 1) * B`.
    rw [Nat.add_mul, Nat.one_mul]
    omega
~~~

**Meta:** se todos os expoentes da lista são ≤ℓ(n), o comprimento da fita concatenada é ≤|es|·B, com B=2ℓ(ℓ(n))+3.

A prova é por indução: no caso vazio, 0≤0·B. No caso e::tail, o comprimento total é a soma do código da cabeça e da fita da cauda. A cabeça tem comprimento ≤B. Pela hipótese indutiva, a cauda tem comprimento ≤tail.length·B, desde que seus elementos respeitem a cota. Somando, o total é ≤B+tail.length·B=(tail.length+1)·B.

**Leitura de táticas:**
- induction es with: a hipótese h_bounds depende de es; a hipótese indutiva permite receber a cota da cauda.
- simp [encodeExponents] resolve a base.
- simp only [...] abre a definição da fita e os comprimentos de concatenação e cons.
- he_le usa h_bounds e List.mem_cons_self: e é o primeiro elemento de e::tail.
- h_head usa o limite do código de um expoente.
- h_tail_bounds é uma função: para x∈tail, List.mem_cons_of_mem e hx prova x∈e::tail, permitindo aplicar h_bounds.
- h_tail := ih h_tail_bounds usa a hipótese indutiva com a premissa correta.
- rw [Nat.add_mul, Nat.one_mul] distribui (tail.length+1)·B.
- omega encerra a soma de limites já demonstrados.

Aqui surge o fator k na cota final. Ele não aparece no limite de um único código; resulta da soma de k parcelas.

## 5.4. Codificador completo e método de descrição

### primeEncode

~~~lean
def primeEncode (ps : List ℕ) (w : BinWord) : BinWord :=
  encodeExponents (extractExponents ps (wordToNat w))
~~~

Composição de três funções:
1. wordToNat w: associa um natural positivo à palavra.
2. extractExponents ps ...: extrai os expoentes relativos à lista.
3. encodeExponents ...: concatena códigos autodelimitados.

A função sempre constrói uma fita, mas nem sempre é uma descrição válida de w. Se faltar algum primo da fatoração, a reconstrução perde informação. Essa distinção será central para ecomplexity_le_primeDescriptionBound.

### decodePrimeWord

~~~lean
def decodePrimeWord
    (ps : List ℕ) (tape : BinWord) : BinWord :=
  match decodeExponents ps.length tape with
  | some (es, []) =>
    let n := reconstructFromExponents ps es
    (bin n).reverse.tail.reverse
  | _ => []
~~~

O decoder lê exatamente ps.length expoentes. O padrão some (es, []) exige simultaneamente sucesso e ausência de sufixo. let n := ... cria uma abreviação local para o produto reconstruído. Depois bin n retorna a forma canônica. reverse.tail.reverse remove o último bit: reverte a lista, remove o primeiro e reverte novamente.

Exemplo: [0,0,0,1,0,1] → [1,0,1,0,0,0] → [0,1,0,0,0] → [0,0,0,1,0].

Qualquer outra saída do parser retorna []. Isso inclui falha e sucesso com sufixo não vazio. A função é total; não se trata de um validador estrito de todo possível código. A palavra vazia é também uma saída legítima.

**Exemplo de informação perdida:** use ps=[2,3] e w=[0,0,0,1,0], N(w)=40. Os expoentes [3,0] reconstroem 8, não 40. bin 8=[0,0,0,1]; retirar o último bit dá [0,0,0], não w. A fita foi construída, mas não produz a palavra inicial.

### decodePrimeWord_encode

~~~lean
theorem decodePrimeWord_encode
    (P : Finset ℕ) (w : BinWord)
    (h_all : ∀ p : ℕ, Nat.Prime p → p ∈ P) :
    decodePrimeWord P.toList
      (primeEncode P.toList w) = w := by

  -- 1. Recover the original exponent list.
  have hd :
      decodeExponents P.toList.length
        (encodeExponents
          (extractExponents P.toList (wordToNat w))) =
      some (extractExponents P.toList (wordToNat w), []) := by
    simpa only [List.append_nil, length_extractExponents]
      using decodeExponents_encode
        (extractExponents P.toList (wordToNat w)) []

  -- 2. Recover the original natural number.
  have hr :=
    reconstruct_extract_eq_self P (wordToNat w)
      (wordToNat_ne_zero w) h_all

  -- 3. Expand the encoder and decoder.
  unfold primeEncode decodePrimeWord

  -- 4. Recover the encoded exponents.
  rw [hd]

  -- 5. Reduce the pattern matching expression.
  change
    (bin (reconstructFromExponents P.toList
      (extractExponents P.toList (wordToNat w)))).reverse.tail.reverse
      = w

  -- 6. Recover the original natural number.
  rw [hr]

  -- 7. Recover the original binary word and its sentinel.
  rw [bin_wordToNat]

  -- 8. Remove the sentinel bit.
  simp [List.reverse_append]
~~~

**Meta:** decodePrimeWord P.toList (primeEncode P.toList w)=w. Na versão original, h_all afirma que P contém todos os primos. O teorema compõe as provas anteriores, sem repetir as induções.

**Estado das metas:**
1. hd é a prova de que a lista de expoentes codificada é lida inteira, com sufixo []. Aplica decodeExponents_encode à lista extraída e ao sufixo vazio. List.append_nil remove a concatenação vazia; length_extractExponents identifica o número de entradas com P.toList.length.
2. hr é a igualdade de reconstrução de N(w). Usa wordToNat_ne_zero para garantir n≠0 e h_all para reconstrução.
3. unfold primeEncode decodePrimeWord expõe o match que recebe a fita da lista de expoentes.
4. rw [hd] resolve a entrada do match para some (lista original,[]).
5. change torna explícito o resultado da ramificação bem-sucedida: a representação binária da reconstrução, sem o último bit, deve ser w.
6. rw [hr] substitui o produto pelo próprio wordToNat w.
7. rw [bin_wordToNat] troca os bits do número por w++[true].
8. simp [List.reverse_append] inverte a concatenação: [true]++reverse w; tail elimina true e reverse recupera w.

A nova prova decodePrimeWord_encode_of_support_subset tem a mesma estrutura, mas usa hr com a inclusão do suporte. O encoder e decoder não mudam.

### primeDescriptionMethod

~~~lean
def primeDescriptionMethod
    (ps : List ℕ) : DescriptionMethod BinWord where
  run tape := Computation.pure (decodePrimeWord ps tape)
~~~

DescriptionMethod BinWord é uma estrutura da Complexitylib, com campo run. where permite preencher seus campos; run tape := ... define o comportamento. A lista ps está fixada pelo parâmetro. O objeto recebe somente tape como programa.

Computation.pure encapsula o valor retornado por decodePrimeWord ps tape no tipo de computação esperado. Isso não afirma que a decodificação custa um passo físico ou tempo constante, nem é uma análise de complexidade temporal. O projeto usa comprimento de descrições, não custo de execução.

M é uma abstração de método determinístico: não se pressupõe que consiga produzir toda palavra. P é informação do método, não parte de cada fita.

### primeDescriptionMethod_produces

~~~lean
theorem primeDescriptionMethod_produces
    (P : Finset ℕ) (w : BinWord)
    (h_all : ∀ p : ℕ, Nat.Prime p → p ∈ P) :
    (primeDescriptionMethod P.toList).Produces
      (primeEncode P.toList w) w := by

  change w ∈ Computation.pure
    (decodePrimeWord P.toList
      (primeEncode P.toList w))

  rw [decodePrimeWord_encode P w h_all]

  exact (Computation.mem_pure_iff w w).mpr rfl
~~~

Produces p x significa x∈M.run p. A meta é mostrar que o programa primeEncode P.toList w produz w para o mesmo método fixado por P.

- change expõe a definição de Produces e de run: w pertence a Computation.pure (decodePrimeWord ...).
- rw [decodePrimeWord_encode P w h_all] transforma a saída em w.
- Computation.mem_pure_iff w w é uma equivalência entre a pertinência à computação pura e a igualdade do valor consigo mesmo; .mpr rfl usa a direção que transforma reflexividade na pertinência requerida.

Esta é a ponte para a desigualdade de complexidade. Uma igualdade de ida e volta é convertida em uma prova de descrição válida reconhecida pela biblioteca.

### primeEncode_length

~~~lean
theorem primeEncode_length
    (ps : List ℕ) (w : BinWord)
    (h_primes : ∀ p ∈ ps, Nat.Prime p) :
    (primeEncode ps w).length ≤
      ps.length * (2 * Nat.log2 w.length + 3) := by

  have hb :=
    extractExponents_bound ps (wordToNat w)
      (wordToNat_ne_zero w) h_primes

  have h :=
    length_encodeExponents_le
      (wordToNat w)
      (extractExponents ps (wordToNat w))
      hb

  rw [length_extractExponents, log2_wordToNat] at h
  exact h
~~~

**Enunciado:** para uma lista ps composta de primos, o comprimento de primeEncode ps w é ≤ps.length·(2 log2 w.length+3). Não há hipótese de suporte incluído: o resultado só mede o tamanho da fita, não sua validade.

1. hb usa extractExponents_bound com n=wordToNat w; wordToNat_ne_zero fornece positividade. Temos a cota de cada expoente.
2. h aplica length_encodeExponents_le com n, a lista extraída e hb. O lado direito contém o comprimento da lista de expoentes e log2(log2 n).
3. rw [length_extractExponents, log2_wordToNat] at h reescreve o comprimento para ps.length e o logaritmo interno para w.length.
4. exact h: primeEncode ps w é definicionalmente encodeExponents da lista extraída; a expressão de h coincide com a meta.

Exemplo: k=3, L=5. ℓ(5)=2; cota 3·(4+3)=21 bits. A fita para 40 tinha 9 bits. 9≤21, mas não é compressão (9>5). A cota garante compressão apenas quando B<L, sob validade.

## 5.5. Prova de crescimento

### compression_pow_step

~~~lean
private theorem compression_pow_step (k : ℕ) :
    (2 : ℕ) ^ (4 * k + 4) * 16 =
      2 ^ (4 * (k + 1) + 4) := by

  have h_exp :
      4 * (k + 1) + 4 = (4 * k + 4) + 4 := by
    omega

  have h_pow :
      (2 : ℕ) ^ (4 * (k + 1) + 4) =
        2 ^ (4 * k + 4) * 2 ^ 4 :=
    (congrArg (fun e : ℕ => (2 : ℕ) ^ e) h_exp).trans
      (pow_add (2 : ℕ) (4 * k + 4) 4)

  have h16 : (2 : ℕ) ^ 4 = 16 := by
    decide

  simpa only [h16] using h_pow.symm
~~~

A identidade serve ao passo de indução no número de primos:

    4(k+1)+4 = (4k+4)+4
    2^(4(k+1)+4) = 2^(4k+4) · 2^4
                  = 2^(4k+4) · 16.

private theorem indica uma declaração interna do módulo. h_exp é a igualdade dos expoentes, provada por omega. congrArg aplica a função e↦2^e aos dois lados. O resultado termina em uma potência cujo expoente é uma soma; .trans (pow_add ...) usa transitividade de igualdade para separar as potências. h16 calcula 2^4=16. h_pow está na direção contrário à meta, por isso h_pow.symm troca os lados. simpa only [h16] conclui após substituir 16.

### compression_growth_aux

~~~lean
private theorem compression_growth_aux (k : ℕ) :
    (k + 1) * (2 * (4 * k + 4) + 3) ≤
      2 ^ (4 * k + 4) := by

  induction k with
  | zero =>
    decide

  | succ k ih =>
    have h₁ :
        k + 1 + 1 ≤ 2 * (k + 1) := by
      omega

    have h₂ :
        2 * (4 * (k + 1) + 4) + 3 ≤
          2 * (2 * (4 * k + 4) + 3) := by
      omega

    calc
      (k + 1 + 1) * (2 * (4 * (k + 1) + 4) + 3)
          ≤ (2 * (k + 1)) *
              (2 * (2 * (4 * k + 4) + 3)) :=
            Nat.mul_le_mul h₁ h₂

      _ = ((k + 1) * (2 * (4 * k + 4) + 3)) * 4 := by
        ring

      _ ≤ ((k + 1) * (2 * (4 * k + 4) + 3)) * 16 :=
        Nat.mul_le_mul_left _ (by decide : 4 ≤ 16)

      _ ≤ 2 ^ (4 * k + 4) * 16 :=
        Nat.mul_le_mul_right 16 ih

      _ = 2 ^ (4 * (k + 1) + 4) :=
        compression_pow_step k
~~~

É o lema aritmético que garante uma escolha explícita suficientemente grande. Escreva A(k)=(k+1)(8k+11) e G(k)=2^(4k+4). A meta é A(k)≤G(k).

**Matemática completa:**
- k=0: A(0)=1·11=11 e G(0)=16.
- Suponha A(k)≤G(k).
- k+2≤2(k+1), pois k≥0.
- 8(k+1)+11=8k+19≤16k+22=2(8k+11).
- Multiplicando as duas desigualdades não negativas, A(k+1)≤4A(k).
- Como 4≤16, 4A(k)≤16A(k).
- Pela hipótese de indução, 16A(k)≤16G(k).
- G(k+1)=16G(k), pela lei de potências.
- Logo A(k+1)≤G(k+1).

**Leitura do calc:**
1. induction k with: base zero, passo succ k ih.
2. decide verifica a comparação 11≤16 na base.
3. h₁ e h₂ são os dois limites lineares, resolvidos por omega.
4. A primeira linha usa Nat.mul_le_mul h₁ h₂. Não se está multiplicando desigualdades envolvendo números negativos.
5. A segunda linha é igualdade polinomial; ring reconhece o fator 4.
6. A terceira usa Nat.mul_le_mul_left _ (by decide : 4≤16).
7. A quarta usa Nat.mul_le_mul_right 16 ih, multiplicando a desigualdade indutiva por 16.
8. A última aplica compression_pow_step k. O calc combina todos os passos.

Por que não usar omega diretamente para a meta inteira? O produto de expressões dependentes de k e a potência de 2 não são aritmética linear. A prova fornece as propriedades não lineares por lemas específicos; omega cuida das partes lineares.

### exists_compression_length

~~~lean
theorem exists_compression_length (k : ℕ) :
    ∃ L : ℕ, k * (2 * Nat.log2 L + 3) < L := by

  refine ⟨2 ^ (4 * k + 4), ?_⟩

  have h_log :
      Nat.log2 (2 ^ (4 * k + 4)) = 4 * k + 4 := by
    rw [Nat.log2_eq_log_two, Nat.log_pow (by decide)]

  rw [h_log]

  calc
    k * (2 * (4 * k + 4) + 3)
        < (k + 1) * (2 * (4 * k + 4) + 3) := by
          rw [Nat.add_mul, Nat.one_mul]
          omega

    _ ≤ 2 ^ (4 * k + 4) :=
      compression_growth_aux k
~~~

**Enunciado:** para qualquer k, existe L com k(2ℓ(L)+3)<L. Isso é uma existência com testemunho explícito, não uma escolha arbitrária de um número enorme.

Escolha L=2^(4k+4). Então ℓ(L)=4k+4. A cota torna-se k(8k+11). Como 8k+11>0,

    k(8k+11) < (k+1)(8k+11) ≤ 2^(4k+4) = L.

refine ⟨2^(4*k+4), ?_⟩ constrói o testemunho e deixa a obrigação de provar a desigualdade. h_log calcula o logaritmo exato por Nat.log_pow. rw [h_log] substitui o logaritmo. O calc usa a desigualdade estrita (distribui a multiplicação, depois omega) e o lema de crescimento.

| k | L escolhido | ℓ(L) | cota |
|---:|---:|---:|---:|
| 0 | 16 | 4 | 0 |
| 1 | 256 | 8 | 19 |
| 2 | 4096 | 12 | 54 |
| 3 | 65536 | 16 | 105 |

A escolha é suficiente, não ótima. A prova não precisa construir fisicamente a lista de bits nem procurar um comprimento mínimo. O resultado fornece um número e a prova de sua propriedade.

## 5.6. A demonstração original da infinitude

### infinite_primes_by_incompressibility

~~~lean
theorem infinite_primes_by_incompressibility :
    Set.Infinite {p : ℕ | Nat.Prime p} := by

  classical

  -- 1. Assume that the set of primes is finite.
  intro hfinite

  let P : Finset ℕ := hfinite.toFinset

  -- 2. Every prime belongs to P.
  have h_all : ∀ p : ℕ, Nat.Prime p → p ∈ P := by
    intro p hp
    exact hfinite.mem_toFinset.mpr hp

  -- 3. Every element of P is prime.
  have h_primes : ∀ p ∈ P.toList, Nat.Prime p := by
    intro p hp
    exact hfinite.mem_toFinset.mp
      (Finset.mem_toList.mp hp)

  -- 4. Choose a sufficiently large word length.
  obtain ⟨L, hL⟩ :=
    exists_compression_length P.toList.length

  -- 5. Choose an incompressible word of length L relative to the fixed method.
  obtain ⟨w, hw, h_incomp⟩ :=
    exists_incompressible_word
      (primeDescriptionMethod P.toList) L

  -- 6. Construct a valid description of w.
  have h_produces :=
    primeDescriptionMethod_produces P w h_all

  -- 7. Bound the complexity by the description length.
  have h_complexity :
      (primeDescriptionMethod P.toList).ecomplexity w ≤
        ((primeEncode P.toList w).length : ℕ∞) :=
    DescriptionMethod.ecomplexity_le_length h_produces

  -- 8. Show that the description is shorter than L.
  have h_bound :=
    primeEncode_length P.toList w h_primes

  rw [hw] at h_bound

  have h_short :
      (primeEncode P.toList w).length < L :=
    lt_of_le_of_lt h_bound hL

  -- 9. Combine the complexity bounds in ℕ∞ and transfer back to ℕ.
  have h_long :
      L ≤ (primeEncode P.toList w).length :=
    ENat.natCast_le_natCast.mp
      (le_trans h_incomp h_complexity)

  -- 10. Contradiction.
  exact (not_lt_of_ge h_long) h_short
~~~

**Enunciado final original:** Set.Infinite {p : ℕ | Nat.Prime p}. Nenhuma hipótese externa. Set.Infinite é a negação de Set.Finite. A prova introduz a hipótese de finitude e chega a False.

**Demonstração em português antes do Lean:**
Suponha que todos os primos formam um conjunto finito P, com k elementos. Fixe sua enumeração e seu método D_P. Escolha L com B_P(L)<L. Incompressibilidade fornece w de comprimento L com K_D_P(w)≥L. Como P contém todos os primos, a fita E_P(w) é válida. Portanto

    L ≤ K_D_P(w) ≤ |E_P(w)| ≤ B_P(L) < L.

A cadeia implica L<L. Absurdo. Não existe um conjunto finito contendo todos os primos.

**Código, bloco por bloco:**
- classical disponibiliza raciocínio clássico e instâncias para formar o Finset da hipótese de finitude.
- intro hfinite: como a meta é a negação de finitude, a hipótese hfinite passa ao contexto e a meta se torna False.
- let P : Finset ℕ := hfinite.toFinset: representa o conjunto finito supostamente completo.
- h_all: para p primo, hfinite.mem_toFinset.mpr hp leva a prova de pertinência ao conjunto original para pertinência a P.
- h_primes: para p na lista P.toList, Finset.mem_toList.mp hp leva a pertinência para P. hfinite.mem_toFinset.mp transforma de volta em pertinência ao conjunto de primos, isto é, Nat.Prime p.
- obtain ⟨L,hL⟩: a existência de comprimento fornece L e k(2ℓ(L)+3)<L. k é P.toList.length.
- obtain ⟨w,hw,h_incomp⟩: escolhe uma palavra para o método já fixado e obtém |w|=L e L≤K.
- h_produces: a fita codificada produz w pela hipótese global h_all.
- h_complexity: o teorema da biblioteca ecomplexity_le_length implica K≤|E|.
- h_bound: a cota de comprimento vale porque todos os elementos de P.toList são primos. rw [hw] at h_bound troca w.length por L.
- h_short := lt_of_le_of_lt h_bound hL combina |E|≤B e B<L. É uma desigualdade estrita natural.
- h_long: le_trans h_incomp h_complexity combina L≤K e K≤|E| em ℕ∞. Como L e |E| são naturais, ENat.natCast_le_natCast.mp volta a ℕ. Agora temos L≤|E|.
- exact (not_lt_of_ge h_long) h_short: a primeira expressão diz que não é verdade |E|<L; h_short prova exatamente |E|<L; resultado False.

**Mapa das hipóteses:** h_all é usada para recuperar a palavra, h_primes para limitar o comprimento, hL para obter compressão estrita, hw para substituir o comprimento, h_incomp para obter o limite inferior. Cada uma tem uma função diferente. Não confunda h_all (todo primo pertence a P) com h_primes (todo membro de P é primo).

A prova permanece no repositório. O módulo novo demonstra uma consequência mais geral sem invocá-la. A auditoria verifica essa separação.

## 5.7. Laboratório de ponta a ponta

~~~lean
import KolmogorovPrimes.InfinitudePrimes
open KolmogorovPrimes
#eval extractExponents [2,3,5,7] 360
#eval reconstructFromExponents [2,3,5,7] [3,2,1,0]
#eval reconstructFromExponents [2,3] [3]
#eval encodeExponents [3,0,1]
#eval decodeExponents 3 (encodeExponents [3,0,1])
#eval primeEncode [2,3,5] [false,false,false,true,false]
#eval decodePrimeWord [2,3,5]
  (primeEncode [2,3,5] [false,false,false,true,false])
#eval decodePrimeWord [2,3]
  (primeEncode [2,3] [false,false,false,true,false])
~~~

Resultados esperados: [3,2,1,0]; 360; 0; [false,true,false,true,true,true,false,true,true]; some ([3,0,1],[]); a mesma fita; [false,false,false,true,false]; [false,false,false]. São exercícios executáveis sugeridos, não uma nova execução verificada aqui.

## 5.8. Revisão ativa

1. Para P=[2,3,5] e n=150, obtenha a lista de expoentes e reconstrua n.
2. Prove e≤L usando somente divisibilidade, monotonicidade da potência, logaritmo e sentinela.
3. Demonstre por indução a correção da lista de expoentes com sufixo arbitrário.
4. Por que h_all não aparece em primeEncode_length?
5. Qual a diferença entre h_bound e h_short na prova final?
6. Como L é escolhido? Por que k(8k+11)<(k+1)(8k+11)?
7. Por que a desigualdade de comprimento sozinha não é suficiente para obter um limite de complexidade?
8. Reescreva a prova original sem código, em seis frases.
9. O que aconteceria se a cota fosse B≤L, em vez de B<L?
10. Qual o papel da coerção ℕ→ℕ∞?

Respostas: 1. 150=2¹·3¹·5²; [1,1,2]; produto 150. 2. 2^e≤p^e≤N(w); ℓ(2^e)≤ℓ(N(w)); e≤L. 3. base nenhuma entrada; cons recupera primeiro código e chama ih para a cauda com o mesmo sufixo. 4. comprimento depende só de p≥2 e divisibilidade, não da reconstrução completa. 5. h_bound é cota não estrita da fita; h_short compara a fita estritamente com L. 6. L=2^(4k+4), e o fator 8k+11 é positivo. 7. A fita precisa produzir w. 8. use a prova em português da seção 5.6. 9. não haveria contradição se ambos fossem iguais. 10. comparar comprimento com complexidade estendida sem perder a ordem.

**Checkpoint oral:** faça o exemplo de 40 e explique a cadeia L≤K≤|E|≤B<L sem olhar para o código. Depois aponte as quatro provas que justificam as quatro relações.
