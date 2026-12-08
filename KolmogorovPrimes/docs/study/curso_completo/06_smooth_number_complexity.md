# 6. SmoothNumberComplexity.lean — generalização e novos resultados

[Voltar ao índice](README.md) · [Anterior](05_infinitude.md) · [Próximo](07_auditoria.md)

Fonte principal: [SmoothNumberComplexity.lean](https://github.com/gabrielrmachado/intro-lean-2026/blob/6b4fa373965134fe79ddb8159e546ea165d13f51/KolmogorovPrimes/KolmogorovPrimes/SmoothNumberComplexity.lean). Este capítulo é o mais importante para defender a contribuição atual. O arquivo contém duas definições e oito teoremas. Todos os oito foram compilados e auditados no ambiente informado pelo autor.

O projeto original provava a infinitude assumindo todos os primos num conjunto finito. Essa hipótese é contraditória. Não era necessária para recuperar um número individual. A extensão substitui a hipótese global pela condição S_{N(w)}⊆P, que pode ser satisfeita por conjuntos finitos reais. Não modifica os algoritmos originais.

Antes de abrir cada prova, é indispensável compreender as interfaces usadas da Complexitylib. As declarações da biblioteca a seguir são excertos da revisão fixada pelo lake-manifest, não implementações próprias do projeto.

## 6.1. A ponte para Complexitylib

Fontes: [Basic.lean da biblioteca](https://github.com/cslib-community/cslib-frontier/blob/fc70c51eddf647ccd145be50dde5c192c6e8bb12/CslibFrontier/Computability/Kolmogorov/Basic.lean) e [Incompressibility.lean da biblioteca](https://github.com/cslib-community/cslib-frontier/blob/fc70c51eddf647ccd145be50dde5c192c6e8bb12/CslibFrontier/Computability/Kolmogorov/Incompressibility.lean).


### DescriptionMethod

~~~lean
structure DescriptionMethod (α : Type*) where
  /-- The computation of the program `p`. -/
  run : List Bool → Computation α
~~~

Uma estrutura agrupa campos. Aqui α é o tipo de objetos produzidos. O campo run transforma uma fita List Bool em uma Computation α. O tipo Computation representa o processo de obtenção de um valor; uma saída pode não ser produzida. O projeto especializa α como BinWord e usa um decoder total encapsulado em Computation.pure. O método é determinístico: uma fita válida não descreve duas saídas distintas.

O nome DescriptionMethod não exige uma máquina universal. O campo run do método de fatoração depende de uma lista ps previamente fixada.

### Produces

~~~lean
def Produces (p : List Bool) (x : α) : Prop :=
  x ∈ M.run p
~~~

No contexto da biblioteca, M é um DescriptionMethod α. A expressão M.Produces p x é uma proposição: x pertence à computação obtida ao executar M.run p. Isso não quer dizer que p é a menor descrição; somente que p produz x. O código do projeto demonstra essa relação para a fita calculada pelo encoder.

### ecomplexity

~~~lean
noncomputable def ecomplexity (x : α) : ℕ∞ :=
  ⨅ (p : List Bool) (_ : M.Produces p x), (p.length : ℕ∞)
~~~

Leia ⨅ como ínfimo. A expressão percorre conceitualmente todas as fitas p e restringe-se às que satisfazem M.Produces p x. Cada valor candidato é p.length convertido para ℕ∞. O ínfimo é o menor comprimento quando existe uma descrição. Quando a família é vazia, é ⊤, o infinito nesse tipo.

O nome noncomputable declara que não se fornece um procedimento executável para calcular essa grandeza em geral. Não se pode usar #eval ecomplexity como se fosse uma função usual de compressão. A prova trabalha com propriedades da definição, e não calculando a complexidade de cada palavra.

### ecomplexity_le_length

~~~lean
theorem ecomplexity_le_length (h : M.Produces p x) : M.ecomplexity x ≤ p.length :=
  iInf₂_le p h
~~~

Se h é uma prova de que p produz x, então a complexidade de x é ≤ p.length. Isso é verdadeiro porque o menor elemento de uma família não excede nenhum de seus elementos. iInf₂_le p h é exatamente o lema de limite superior do ínfimo indexado por dois argumentos: a fita e sua prova de validade.

Exemplo: se uma fita de 9 bits produz w, K≤9. Outra fita de 4 bits pode produzir a mesma palavra, tornando K ainda menor. A cota não determina o valor exato.

### encard_setOf_ecomplexity_lt

~~~lean
theorem encard_setOf_ecomplexity_lt (r : ℕ) : {x | M.ecomplexity x < r}.encard < 2 ^ r := by
  classical
  let f (x : α) : List Bool :=
    if h : ∃ p : List Bool, p.length < r ∧ M.Produces p x then h.choose else []
  have hf {x : α} (hx : M.ecomplexity x < r) : (f x).length < r ∧ M.Produces (f x) x := by
    have h := ecomplexity_lt_natCast_iff.mp hx
    simpa only [f, h, ↓reduceDIte] using h.choose_spec
  have hle : {x | M.ecomplexity x < r}.encard ≤ {p : List Bool | p.length < r}.encard :=
    Set.encard_le_encard_of_injOn (fun _ hx => (hf hx).1)
      fun _ hx _ hy hxy => (hf hx).2.unique (hxy ▸ (hf hy).2)
  have htop : {p : List Bool | p.length < r}.encard ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp)
      (le_self_add.trans_eq (BitString.encard_setOf_length_lt_add_one r))
  rw [← ENat.add_one_le_iff (ne_top_of_le_ne_top htop hle),
    ← BitString.encard_setOf_length_lt_add_one r]
  exact add_le_add_left hle 1
~~~

**Enunciado:** o número de objetos de complexidade menor que r é estritamente inferior a 2^r. Isso formaliza o argumento de contagem das fitas curtas.

Para compreender o corpo, considere C={x | K_M(x)<r} e T={p | |p|<r}. Para cada x∈C existe pelo menos uma fita curta que produz x. Escolha uma delas e chame-a f(x). Se f(x)=f(y), a mesma fita produz x e y. Como o método é determinístico, x=y. Logo f é injetiva de C para T. Portanto |C|≤|T|=2^r−1<2^r.

**Leitura da implementação da biblioteca:**

1. classical permite a escolha de uma fita testemunha sem fornecer algoritmo de seleção.
2. let f ... usa uma decisão dependente (if h : ∃ ...). Para objetos com testemunho, h.choose escolhe uma fita; caso contrário, retorna [] como fallback. O argumento só considera objetos de C.
3. hf prova as duas propriedades da fita escolhida: comprimento <r e produção do objeto. ecomplexity_lt_natCast_iff.mp hx extrai existência de uma fita curta; h.choose_spec fornece a prova correspondente. simp com ↓reduceDIte resolve a ramificação verdadeira.
4. hle aplica Set.encard_le_encard_of_injOn. O primeiro argumento mostra que f leva elementos de C para T. O segundo mostra que a aplicação é injetiva, usando unicidade de saída da computação (.unique). Se as fitas são iguais, hxy ▸ transporta a segunda prova para a mesma fita.
5. htop registra que T tem cardinalidade finita. A identidade BitString.encard_setOf_length_lt_add_one r estabelece a relação entre a cardinalidade das fitas curtas, mais um, e 2^r.
6. Os dois rw convertem a desigualdade estrita em uma não estrita com +1, e reescrevem 2^r como a cardinalidade das fitas mais um.
7. add_le_add_left hle 1 adiciona uma unidade aos dois lados da desigualdade de cardinalidades.

A prova usa escolha clássica para obter uma função testemunha, não um compressor executável. O projeto usa o resultado como um lema da biblioteca; não o reimplementa.

### exists_mem_le_ecomplexity

~~~lean
theorem exists_mem_le_ecomplexity {s : Set α} {r : ℕ} (hs : 2 ^ r ≤ s.encard) :
    ∃ x ∈ s, r ≤ M.ecomplexity x := by
  by_contra! h
  exact (hs.trans (Set.encard_le_encard (t := {x | M.ecomplexity x < r}) h)).not_gt
    (M.encard_setOf_ecomplexity_lt r)
~~~

Suponha que um conjunto s tenha pelo menos 2^r objetos. Se todos tivessem complexidade <r, s estaria contido em C. Assim 2^r≤|s|≤|C|<2^r, impossível. Portanto algum x∈s possui complexidade pelo menos r. A prova da biblioteca usa by_contra! para negar a existência e simplificar a negação até a inclusão desejada; a monotonicidade de encard contradiz o resultado anterior.

### exists_length_eq_le_ecomplexity

~~~lean
theorem exists_length_eq_le_ecomplexity (n : ℕ) :
    ∃ x : List Bool, x.length = n ∧ n ≤ M.ecomplexity x :=
  M.exists_mem_le_ecomplexity (BitString.encard_setOf_length_eq n).ge
~~~

Escolhendo s como as palavras de comprimento n, a cardinalidade desse conjunto é exatamente 2^n. O lema BitString.encard_setOf_length_eq n fornece a identidade; .ge permite usá-la como a desigualdade exigida pelo lema anterior. A declaração exists_incompressible_word de Basic.lean é uma especialização direta desta interface.

O argumento de contagem e a construção da palavra incompressível são reutilizados da biblioteca, não reivindicados como uma formalização nova. O trabalho fornece o método de descrição aritmético e as provas que tornam possível aplicar essas interfaces.

## 6.2. Generalização da reconstrução


### reconstruct_extract_eq_self_of_support_subset

~~~lean
theorem reconstruct_extract_eq_self_of_support_subset
    (P : Finset ℕ) (n : ℕ) (hn : n ≠ 0)
    (h_support : n.factorization.support ⊆ P) :
    reconstructFromExponents P.toList
      (extractExponents P.toList n) = n := by
  rw [reconstruct_extract_eq_prod, Finset.prod_map_toList]
  have h_prod :
      n.factorization.support.prod
        (fun p => p ^ n.factorization p) =
      P.prod (fun p => p ^ n.factorization p) := by
    apply Finset.prod_subset h_support
    intro p hp hnot
    have hz : n.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp hnot
    simp [hz]
  rw [← h_prod]
  exact Nat.prod_factorization_pow_eq_self hn
~~~

**Leia a assinatura:** P:Finset ℕ; n:ℕ; hn:n≠0; h_support:n.factorization.support⊆P. A meta é que a reconstrução de n seja n. Compare com reconstruct_extract_eq_self: h_all foi substituída por h_support. Não é necessário provar que todos os membros de P são primos nesta declaração.

Matemática: n é o produto sobre seu suporte. Ao estender o índice do produto de S_n para P, cada termo adicional é p⁰=1. Portanto o produto permanece n. O conjunto finito evita repetições, e n≠0 permite aplicar a identidade de fatoração.

**Metas em ordem:**
1. rw [reconstruct_extract_eq_prod, Finset.prod_map_toList] converte a reconstrução em P.prod (fun p => p ^ F_n(p)).
2. have h_prod é a igualdade entre o produto no suporte e o produto em P. apply Finset.prod_subset h_support usa a inclusão fornecida diretamente.
3. A meta auxiliar é provar que todo p∈P que não pertence ao suporte fornece 1. intro p hp hnot introduz as condições. hz := Finsupp.notMem_support_iff.mp hnot diz F_n(p)=0. simp [hz] conclui.
4. rw [← h_prod] substitui o produto maior pelo menor.
5. exact Nat.prod_factorization_pow_eq_self hn prova o resultado.

Para n=40 e P={2,3,5}, a inclusão é real: suporte {2,5}⊆P. Para P={2,3}, a hipótese não pode ser demonstrada e o teorema não se aplica. A ausência de h_all é o ganho central.

### decodePrimeWord_encode_of_support_subset

~~~lean
theorem decodePrimeWord_encode_of_support_subset
    (P : Finset ℕ) (w : BinWord)
    (h_support : (wordToNat w).factorization.support ⊆ P) :
    decodePrimeWord P.toList (primeEncode P.toList w) = w := by
  have hd :
      decodeExponents P.toList.length
        (encodeExponents (extractExponents P.toList (wordToNat w))) =
      some (extractExponents P.toList (wordToNat w), []) := by
    simpa only [List.append_nil, length_extractExponents]
      using decodeExponents_encode (extractExponents P.toList (wordToNat w)) []
  have hr :=
    reconstruct_extract_eq_self_of_support_subset P (wordToNat w)
      (wordToNat_ne_zero w) h_support
  unfold primeEncode decodePrimeWord
  rw [hd]
  change
    (bin (reconstructFromExponents P.toList
      (extractExponents P.toList (wordToNat w)))).reverse.tail.reverse = w
  rw [hr, bin_wordToNat]
  simp [List.reverse_append]
~~~

Este teorema estende a garantia de ida e volta de primeEncode e decodePrimeWord a qualquer P contendo o suporte de N(w). h_support é sobre o número associado a w, não sobre w diretamente.

A prova tem as mesmas etapas da original:
- hd prova que a codificação dos expoentes pode ser lida integralmente. Aplique decodeExponents_encode à lista extraída, com sufixo []. simpa only elimina ++[] e troca o comprimento pelo de P.toList.
- hr agora usa reconstruct_extract_eq_self_of_support_subset; a positividade vem de wordToNat_ne_zero w e a inclusão é dada por h_support.
- unfold abre encoder e decoder; rw [hd] resolve o parser.
- change mostra a meta residual: retirar a sentinela dos bits da reconstrução deve fornecer w.
- rw [hr, bin_wordToNat] transforma a reconstrução em N(w) e depois os bits em w++[true].
- simp [List.reverse_append] elimina a sentinela.

**Dica de estudo:** não decore hd. Entenda que ela certifica a leitura da lista de exponentes, enquanto hr certifica o valor aritmético do produto. As duas igualdades são de tipos diferentes e cumprem funções diferentes. Se P não contiver o suporte, hd ainda é verdadeira, mas hr pode ser falsa.

### primeDescriptionMethod_produces_of_support_subset

~~~lean
theorem primeDescriptionMethod_produces_of_support_subset
    (P : Finset ℕ) (w : BinWord)
    (h_support : (wordToNat w).factorization.support ⊆ P) :
    (primeDescriptionMethod P.toList).Produces
      (primeEncode P.toList w) w := by
  change w ∈ Computation.pure
    (decodePrimeWord P.toList (primeEncode P.toList w))
  rw [decodePrimeWord_encode_of_support_subset P w h_support]
  exact (Computation.mem_pure_iff w w).mpr rfl
~~~

A biblioteca precisa de uma prova no formato Produces, não apenas de uma igualdade do decoder. Esta declaração é a adaptação da corretude funcional para a interface de complexidade.

A tática change expõe a definição de Produces, reduzindo M.run à Computation.pure da saída do decoder. rw aplica a versão generalizada da ida e volta. Agora a meta é w∈Computation.pure w. O lema Computation.mem_pure_iff transforma a pertinência em igualdade, e .mpr rfl fecha a meta.

O resultado estabelece que E_P(w) é **uma** descrição válida. Não garante que seja a menor descrição. A próxima prova usa essa distinção.

## 6.3. Cota de complexidade e propriedade aritmética

### primeDescriptionBound

~~~lean
def primeDescriptionBound (P : Finset ℕ) (L : ℕ) : ℕ :=
  P.card * (2 * Nat.log2 L + 3)
~~~

A definição devolve o número B_P(L)=|P|(2·ℓ(L)+3). P.card conta os elementos sem repetições; Nat.log2 é o logaritmo inteiro. A cota tem tipo ℕ, pois mede bits e é finita.

Para P={2,3} e L=64, k=2, ℓ(64)=6, B=30. Para P={2,3,5}, L=5, B=21. Não se calcula o comprimento efetivo do código de cada palavra: a função usa somente k e L.

O caso P=∅ dá B=0 para qualquer L. A condição de suporte contido no vazio só vale quando N(w)=1, isto é, w vazia. Isso mostra por que é importante respeitar o domínio da hipótese.

### ecomplexity_le_primeDescriptionBound

~~~lean
theorem ecomplexity_le_primeDescriptionBound
    (P : Finset ℕ) (w : BinWord)
    (h_primes : ∀ p ∈ P, Nat.Prime p)
    (h_support : (wordToNat w).factorization.support ⊆ P) :
    (primeDescriptionMethod P.toList).ecomplexity w ≤
      (primeDescriptionBound P w.length : ℕ∞) := by
  have h_produces :=
    primeDescriptionMethod_produces_of_support_subset P w h_support
  have h_complexity :
      (primeDescriptionMethod P.toList).ecomplexity w ≤
        ((primeEncode P.toList w).length : ℕ∞) :=
    DescriptionMethod.ecomplexity_le_length h_produces
  have h_list : ∀ p ∈ P.toList, Nat.Prime p := by
    intro p hp
    exact h_primes p (Finset.mem_toList.mp hp)
  have h_length :
      (primeEncode P.toList w).length ≤
        primeDescriptionBound P w.length := by
    simpa [primeDescriptionBound] using
      primeEncode_length P.toList w h_list
  exact h_complexity.trans (ENat.natCast_le_natCast.mpr h_length)
~~~

**Enunciado matemático:** se todos os membros de P são primos e S_{N(w)}⊆P, então K_{D_P}(w)≤B_P(|w|). Esta é a ponte principal do trabalho.

**Por que duas hipóteses?**
- h_primes: garante que os expoentes extraídos respeitem a cota aritmética, por meio do resultado primeEncode_length.
- h_support: garante que a fita seja uma descrição válida por reconstrução completa. Uma fita curta que não produz w não limita K(w).

**Passo a passo:**
1. h_produces é uma prova de validade da fita, usando o teorema imediatamente anterior e h_support.
2. h_complexity aplica ecomplexity_le_length da biblioteca: K≤|E_P(w)| em ℕ∞.
3. h_list traduz primalidade dos elementos do Finset para primalidade dos elementos de sua lista. intro p hp fornece a entrada e sua pertinência; Finset.mem_toList.mp hp leva hp para p∈P; h_primes p ... entrega Nat.Prime p.
4. h_length usa primeEncode_length e simplifica primeDescriptionBound. A simplificação também identifica P.toList.length com P.card. Resultado em ℕ: |E_P(w)|≤B_P(|w|).
5. ENat.natCast_le_natCast.mpr h_length leva a desigualdade para ℕ∞. h_complexity.trans ... combina K≤|E| e |E|≤B.

**Rastreamento de tipos:** h_produces é uma proposição de validade; h_complexity tem ordem em ℕ∞; h_length tem ordem em ℕ. A última linha precisa da coerção para unir as desigualdades. Sem ela haveria uma incompatibilidade de tipos.

Para o exemplo de 40 e P={2,3,5}, a fita tem 9 bits e B=21. Assim K≤9≤21. Não se afirma K=9 nem que a palavra de 5 bits foi comprimida.

### exists_prime_factor_outside_of_high_complexity

~~~lean
theorem exists_prime_factor_outside_of_high_complexity
    (P : Finset ℕ) (w : BinWord)
    (h_primes : ∀ p ∈ P, Nat.Prime p)
    (h_complexity :
      (primeDescriptionBound P w.length : ℕ∞) <
        (primeDescriptionMethod P.toList).ecomplexity w) :
    ∃ p : ℕ, Nat.Prime p ∧ p ∣ wordToNat w ∧ p ∉ P := by
  classical
  by_contra h
  have h_support : (wordToNat w).factorization.support ⊆ P := by
    intro p hp
    by_contra hpP
    rw [Nat.support_factorization] at hp
    have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ wordToNat w :=
      Nat.dvd_of_mem_primeFactorsList
        (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hp)
    exact h ⟨p, hp_prime, hp_dvd, hpP⟩
  exact (not_lt_of_ge
    (ecomplexity_le_primeDescriptionBound P w h_primes h_support))
    h_complexity
~~~

**Enunciado matemático:** para uma palavra w cuja complexidade relativa excede B_P(|w|), existe um primo p que divide N(w) e não pertence a P.

Contrapositiva da cota anterior:
- A: S_{N(w)}⊆P.
- B: K≤B_P(L).
- A⇒B.
- K>B é ¬B; portanto ¬A.
- A negação da inclusão significa que existe p no suporte e fora de P. Todo elemento do suporte de N(w)>0 é primo e divisor desse número.

A prova usa dois níveis de contradição. Imagine a situação em que não existe nenhum fator externo. Então qualquer fator p necessariamente está em P. Logo a cota de complexidade se aplica e contradiz a premissa de complexidade elevada.

**Código e contexto:**
1. classical permite raciocínio clássico. by_contra h transforma a meta existencial em False e coloca no contexto h : ¬∃ p, Nat.Prime p ∧ p∣N(w) ∧ p∉P.
2. have h_support abre a inclusão. intro p hp introduz um elemento arbitrário do suporte.
3. by_contra hpP nega p∈P. A meta local agora é False.
4. rw [Nat.support_factorization] at hp transforma a pertinência ao suporte em pertinência a primeFactors.
5. Nat.prime_of_mem_primeFactors hp prova hp_prime. A equivalência Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hp passa da versão Finset para a lista de fatores; Nat.dvd_of_mem_primeFactorsList conclui hp_dvd.
6. ⟨p,hp_prime,hp_dvd,hpP⟩ constrói o testemunho proibido por h. exact h ... fecha a contradição interna e estabelece h_support.
7. A cota ecomplexity_le_primeDescriptionBound aplicada a h_support fornece K≤B. not_lt_of_ge converte isso em ¬(B<K), que aplicada a h_complexity produz False.

**Exemplo intuitivo:** P={2,3} e N(w)=40. O fator 5 está fora de P. A fita obtida dos expoentes relativos a P reconstitui 8. A palavra associada a 40 não tem recuperação correta por esse encoder. A implicação formal usa alta complexidade como premissa; o exemplo de perda de informação por si só não é uma prova de um valor particular de K.

A premissa inclui K=∞. Essa ressalva é essencial: um decoder especializado pode deixar palavras fora da imagem. Não se afirma que uma palavra com fator externo tenha complexidade elevada em todas as máquinas. O código prova a implicação indicada, não uma equivalência universal.

## 6.4. A nova cota quantitativa

### smoothWords

~~~lean
def smoothWords (P : Finset ℕ) (L : ℕ) : Set BinWord :=
  {w | w.length = L ∧ (wordToNat w).factorization.support ⊆ P}
~~~

Definição do conjunto de palavras de comprimento L cujo número associado tem suporte contido em P. A notação {w | ...} cria um Set BinWord a partir de uma propriedade; ∧ exige as duas condições simultaneamente. Não se trata de uma lista que foi enumerada explicitamente.

Para P={2,3}, L=3, os números associados variam de 8 a 15. Os que têm fatores apenas em {2,3} são 8=2³, 9=3² e 12=2²·3. As palavras little-endian correspondentes são [0,0,0], [1,0,0] e [0,0,1]. São três palavras de um universo de oito. Aqui a cota geral será muito folgada; seu interesse ocorre para L grande e k fixo.

Para P igual aos primos até y, a definição corresponde a palavras associadas a números y-suaves no intervalo [2^L,2^(L+1)−1]. Para outros P, é uma restrição mais geral de suporte.

### encard_smooth_words_lt

~~~lean
theorem encard_smooth_words_lt
    (P : Finset ℕ) (L : ℕ)
    (h_primes : ∀ p ∈ P, Nat.Prime p) :
    (smoothWords P L).encard <
      (2 : ℕ∞) ^ (primeDescriptionBound P L + 1) := by
  have h_subset :
      smoothWords P L ⊆
        {w : BinWord |
          (primeDescriptionMethod P.toList).ecomplexity w <
            ((primeDescriptionBound P L + 1 : ℕ) : ℕ∞)} := by
    intro w hw
    change w.length = L ∧
      (wordToNat w).factorization.support ⊆ P at hw
    obtain ⟨hw_length, hw_support⟩ := hw
    have h_upper :=
      ecomplexity_le_primeDescriptionBound P w h_primes hw_support
    rw [hw_length] at h_upper
    exact lt_of_le_of_lt h_upper
      (ENat.natCast_lt_natCast.mpr
        (Nat.lt_succ_self (primeDescriptionBound P L)))
  exact (Set.encard_le_encard h_subset).trans_lt
    ((primeDescriptionMethod P.toList).encard_setOf_ecomplexity_lt
      (primeDescriptionBound P L + 1))
~~~

**Resultado quantitativo:** |S_{P,L}|<2^(B_P(L)+1), quando P é composto de primos.

Prova matemática detalhada:
1. Seja w∈S_{P,L}. Por definição, |w|=L e S_{N(w)}⊆P.
2. Pela cota de complexidade, K_D_P(w)≤B_P(|w|)=B_P(L).
3. Como B é natural finito, B<B+1, portanto K_D_P(w)<B+1.
4. Defina C={w | K_D_P(w)<B+1}. Os passos anteriores mostram S_{P,L}⊆C.
5. Monotonicidade de cardinalidade: |S_{P,L}|≤|C|.
6. Pelo teorema geral da Complexitylib, |C|<2^(B+1).
7. Transitividade: |S_{P,L}|<2^(B+1).

**Por que +1?** A primeira desigualdade admite igualdade K=B. O lema de contagem requer estritamente K<r. O limiar r=B não incluiria necessariamente todos os elementos; r=B+1 inclui.

**Leitura do código:**
- A meta usa (2 : ℕ∞) porque encard retorna cardinalidade estendida.
- have h_subset é uma inclusão em um conjunto definido pela condição de baixa complexidade. A expressão ((primeDescriptionBound P L + 1 : ℕ) : ℕ∞) explicita que B+1 é computado primeiro em ℕ, depois convertido.
- intro w hw: escolha um elemento de smoothWords P L.
- change ... at hw: a pertinência ao conjunto é definicionalmente uma conjunção. Expanda-a.
- obtain ⟨hw_length,hw_support⟩ := hw: extraia as duas provas.
- h_upper é a cota de complexidade para a palavra, com w.length no lado direito.
- rw [hw_length] at h_upper substitui w.length por L.
- Nat.lt_succ_self (primeDescriptionBound P L) prova B<B+1 em ℕ. ENat.natCast_lt_natCast.mpr converte essa prova para ℕ∞.
- lt_of_le_of_lt h_upper ... prova K<B+1. Isso completa a inclusão.
- Set.encard_le_encard h_subset prova a desigualdade não estrita entre cardinalidades.
- .trans_lt combina essa desigualdade com o teorema encard_setOf_ecomplexity_lt do método D_P.

**Exemplo quantitativo:** P={2,3}, L=64. B=30; a cota é |S|<2³¹. Existem 2⁶⁴ palavras no universo, então a proporção é <2⁻³³. Isso não significa que existam aproximadamente 2³¹ números suaves no intervalo; significa somente que o número real está abaixo desse limite.

**Análise crítica:** uma contagem direta de vetores de expoentes e_i∈{0,...,L} fornece |S|≤(L+1)^k, pois o vetor determina o número sob a condição de suporte. Para L=64 e k=2, essa outra cota é 65²=4225, muito menor do que 2³¹. A Mathlib contém ainda cotas aritméticas para números suaves. O novo resultado formal não é uma melhora de limites clássicos, mas uma aplicação verificada da contagem de complexidade a uma codificação aritmética. A comparação direta não constitui um teorema adicional formalizado no código. Essa distinção deve ser explicitada durante a arguição.

**Consequência conceitual:** se B+1≤L, o limite é estritamente menor que 2^L, de modo que nem todas as palavras têm suporte em P. A prova de existência do próximo teorema usa diretamente a versão existencial do princípio de incompressibilidade, não esta cota de cardinalidade.

## 6.5. Aplicação à infinitude dos primos

### exists_word_with_prime_factor_outside

~~~lean
theorem exists_word_with_prime_factor_outside
    (P : Finset ℕ) (L : ℕ)
    (h_primes : ∀ p ∈ P, Nat.Prime p)
    (h_length : primeDescriptionBound P L < L) :
    ∃ w : BinWord, w.length = L ∧
      ∃ p : ℕ, Nat.Prime p ∧ p ∣ wordToNat w ∧ p ∉ P := by
  obtain ⟨w, hw, h_incomp⟩ :=
    exists_incompressible_word (primeDescriptionMethod P.toList) L
  have h_lt : primeDescriptionBound P w.length < L := by
    simpa only [hw] using h_length
  have h_high :
      (primeDescriptionBound P w.length : ℕ∞) <
        (primeDescriptionMethod P.toList).ecomplexity w :=
    lt_of_lt_of_le (ENat.natCast_lt_natCast.mpr h_lt) h_incomp
  exact ⟨w, hw,
    exists_prime_factor_outside_of_high_complexity P w h_primes h_high⟩
~~~

**Enunciado:** dados P de primos, L e h_length:B_P(L)<L, existe w de comprimento L e um primo p divisor de N(w) fora de P.

A ordem das escolhas importa: P e L estão fixados antes da obtenção de w. A palavra é escolhida relativamente a primeDescriptionMethod P.toList.

1. obtain ⟨w,hw,h_incomp⟩ obtém w, hw:w.length=L e h_incomp:L≤K_D_P(w) (em ℕ∞).
2. have h_lt mostra B_P(w.length)<L; simpa only [hw] using h_length usa a igualdade de comprimentos para adaptar a hipótese.
3. h_high combina B_P(w.length)<L (convertida para ℕ∞ por ENat.natCast_lt_natCast.mpr) e L≤K, usando lt_of_lt_of_le. Resultado B<K.
4. O teorema exists_prime_factor_outside_of_high_complexity produz a existência do primo. exact ⟨w,hw,...⟩ entrega o testemunho da palavra, a igualdade de comprimento e a existência interna.

O teorema não recebe uma palavra específica, nem fornece algoritmo eficiente de busca. A conclusão é existencial e mais informativa do que simplesmente "existe um primo fora de P", porque liga o primo a uma palavra de comprimento especificado.

### exists_prime_outside_finset_by_incompressibility

~~~lean
theorem exists_prime_outside_finset_by_incompressibility
    (P : Finset ℕ) (h_primes : ∀ p ∈ P, Nat.Prime p) :
    ∃ p : ℕ, Nat.Prime p ∧ p ∉ P := by
  obtain ⟨L, hL⟩ := exists_compression_length P.card
  have h_length : primeDescriptionBound P L < L := by
    simpa only [primeDescriptionBound] using hL
  obtain ⟨w, hw, p, hp, hdvd, hnot⟩ :=
    exists_word_with_prime_factor_outside P L h_primes h_length
  exact ⟨p, hp, hnot⟩
~~~

**Teorema final da extensão:** para todo conjunto finito P de primos, existe um primo fora de P. A assinatura não exige que P contenha todos os primos nem que seja não vazio.

1. obtain ⟨L,hL⟩ := exists_compression_length P.card escolhe L por meio da prova de crescimento. hL é k(2·ℓ(L)+3)<L, com k=P.card.
2. have h_length : primeDescriptionBound P L < L := by ... adapta hL à definição B_P(L), usando simpa only.
3. obtain ⟨w,hw,p,hp,hdvd,hnot⟩ := exists_word_with_prime_factor_outside ... abre a estrutura existencial e as conjunções: w, |w|=L, p, primalidade, divisibilidade e p∉P.
4. exact ⟨p,hp,hnot⟩ fornece somente o que a conclusão exige. w, hw e hdvd não precisam aparecer no resultado final, embora sejam necessários para obter o testemunho.

**Como obter infinitude:** se o conjunto de todos os primos fosse finito, sua representação Finset P conteria todos os primos. O resultado acima forneceria um primo p∉P, contradição. Essa é a consequência matemática do novo teorema. O projeto também conserva o teorema Set.Infinite original como declaração independente, em vez de substituí-lo.

O novo teorema não chama infinite_primes_by_incompressibility. A auditoria confirma sua ausência na cadeia de dependências, além da ausência dos nomes proibidos de Mathlib.

## 6.6. Mapa das dependências matemáticas

    Basic: bin_wordToNat / wordToNat_ne_zero / log2_wordToNat
       ↓
    SelfTerminatingCode: decodeBar_append + length_bar
       ↓
    InfinitudePrimes: reconstrução, decoder, primeEncode_length, crescimento
       ↓
    SmoothNumberComplexity:
       reconstruct_extract_eq_self_of_support_subset
          ↓
       decodePrimeWord_encode_of_support_subset
          ↓
       primeDescriptionMethod_produces_of_support_subset
          ↓
       ecomplexity_le_primeDescriptionBound
          ├──→ encard_smooth_words_lt (contagem de Complexitylib)
          └──→ exists_prime_factor_outside_of_high_complexity
                  ↓
               exists_word_with_prime_factor_outside
                  ↓
               exists_prime_outside_finset_by_incompressibility

O diagrama é de dependências conceituais, não a árvore exata de constantes coletadas pela auditoria. A cota de cardinalidade e a existência de primo externo são duas consequências paralelas. Não se deve dizer que o teorema final depende necessariamente da cota de cardinalidade: na implementação, ele utiliza a versão existencial da incompressibilidade.

## 6.7. Exercícios de arguição técnica

1. Diferencie h_all, h_primes e h_support.
2. Mostre qual bloco da prova original de reconstrução desaparece na generalização.
3. Explique por que a prova de corretude não precisa que o encoder seja modificado.
4. Derive K≤B sem usar a palavra "incompressibilidade".
5. Derive a existência de fator externo pela contrapositiva.
6. Calcule smoothWords para P={2,3}, L=3.
7. Explique por que a cota de cardinalidade usa a desigualdade estrita e o +1.
8. Compare a cota do código com a contagem direta de expoentes para k=2,L=64.
9. Explique a diferença entre os dois novos teoremas existenciais.
10. Indique precisamente a prova de incompressibilidade fornecida pela biblioteca e a construção própria do projeto.

**Gabarito:** (1) h_all contém todos os primos, h_primes todos os elementos do conjunto são primos, h_support contém só os fatores do número. (2) a derivação de h_subset a partir de h_all. (3) mudou apenas a hipótese necessária à igualdade aritmética. (4) produção ⇒ K≤|E| e comprimento ⇒ |E|≤B. (5) ausência de fator externo implica suporte contido, contradiz K>B. (6) três palavras associadas a 8,9,12. (7) K≤B permite igualdade; K<B+1 é estrita. (8) <2³¹ versus ≤4225, a segunda mais apertada nesse exemplo. (9) um inclui w, comprimento e divisibilidade; o último retém apenas o primo externo e escolhe L. (10) Complexitylib fornece contagem e existência; o projeto fornece a descrição aritmética, a prova de recuperação, a cota e suas aplicações.

**Checkpoint oral:** em dois minutos, explique a contribuição nova, os três resultados centrais e por que não se trata de um avanço no Teorema dos Números Primos. Depois, leia integralmente ecomplexity_le_primeDescriptionBound e encard_smooth_words_lt, justificando cada linha.
