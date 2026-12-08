# Guia de estudo — fatoração, incompressibilidade e Lean 4

Material de preparação para a apresentação e a arguição da INF2290. O artigo é o registro acadêmico do projeto; este guia é um percurso de aprendizagem, em português, com exemplos e perguntas de controle. A versão matemática de referência é o commit 853d1bc53d373493be8f718308581abdd25c0470, validado por compilação integral (4.071 jobs) e nove auditorias.

## 1. A ideia inteira em um minuto

Há 2^L palavras binárias de comprimento L. Existem apenas 2^L − 1 fitas binárias de comprimento menor que L. Um decodificador determinístico produz no máximo uma palavra por fita. Logo, para qualquer decodificador fixo, existe uma palavra de comprimento L que não pode ser descrita por uma fita menor.

O trabalho constrói um decodificador específico: recebe os expoentes de uma fatoração relativa a um conjunto finito P de primos e recupera uma palavra binária. Se todos os fatores primos do número associado à palavra pertencem a P, a descrição é válida e possui tamanho limitado. Se a complexidade relativa da palavra ultrapassa esse limite, algum fator primo está fora de P. Também é possível limitar quantas palavras de um dado comprimento têm todos os fatores em P. Por fim, qualquer conjunto finito de primos deixa algum primo de fora: os primos são infinitos.

**Frase a dominar:** a contribuição é uma integração formalmente verificada entre fatoração aritmética e complexidade descritiva relativa, não a descoberta da infinitude dos primos.

## 2. Notação mínima

| Símbolo | Significado |
|---|---|
| P | Conjunto finito de primos, enumerado em uma ordem fixa |
| k = |P| | Quantidade de elementos de P |
| w, L = |w| | Palavra binária e seu comprimento |
| N(w) | Número positivo que preserva todos os bits de w |
| F_n(p) | Expoente de p na fatoração de n |
| S_n | Suporte da fatoração: primos cujo expoente não é zero |
| E_P | Codificador da palavra pelos expoentes relativos a P |
| D_P | Método de descrição fixado pela lista de primos de P |
| K_{D_P}(w) | Comprimento da menor descrição válida de w para D_P; infinito se não houver descrição |
| ℓ(n) | Nat.log2 n, isto é, parte inteira de log₂ n para n positivo; ℓ(0)=0 |
| B_P(L) | k(2ℓ(L)+3), cota do comprimento da descrição |
| S_{P,L} | Palavras de comprimento L cujos números associados têm suporte contido em P |

**Não confundir:** o suporte S_n é um conjunto de números primos; S_{P,L} é um conjunto de palavras binárias.

## 3. Etapa A: fatoração e suporte

A fatoração de 360 é 2³ × 3² × 5¹. Seu suporte é {2,3,5}.

- P = {2,3,5,7}: os expoentes, na ordem 2,3,5,7, são [3,2,1,0]. O produto volta a ser 360, pois 7⁰ = 1.
- P = {2,3}: os expoentes são [3,2]. O produto dá 72, não 360. Falta o fator 5.

Portanto, para recuperar um número positivo n, não é preciso conhecer todos os primos existentes. Basta que S_n esteja contido em P. É esta a generalização que tornou o projeto reutilizável.

O tipo Finset ℕ representa um conjunto finito sem repetições. P.toList escolhe uma enumeração. Não é necessário que a lista esteja ordenada de forma crescente: importa que a mesma ordem seja usada para codificar e decodificar.

Em Lean, o lema Nat.prod_factorization_pow_eq_self é a identidade do produto da fatoração. O projeto transforma o produto recursivo da lista em produto de conjunto finito e usa Finset.prod_subset. Elementos acrescentados fora do suporte têm expoente zero e não alteram o produto.

**Pergunta de controle:** por que n ≠ 0? Porque zero não é recuperado por uma fatoração em produto de potências de primos. O caso n = 1 é válido: o produto vazio vale 1.

## 4. Etapa B: como preservar uma palavra binária

Os bits estão em little-endian: o primeiro bit tem peso 1, o segundo peso 2, o terceiro peso 4 etc.

[1] vale 1; [1,0] também vale 1; [1,0,0] também vale 1. Se fosse usado apenas o valor numérico, seria impossível descobrir qual era a palavra inicial.

Acrescenta-se um bit 1 **ao final da lista**, que é o lado de maior peso.

| Palavra w | Valor V(w) | Palavra com sentinela | N(w) |
|---|---:|---|---:|
| [] | 0 | [1] | 1 |
| [1] | 1 | [1,1] | 3 |
| [1,0] | 1 | [1,0,1] | 5 |
| [1,0,0] | 1 | [1,0,0,1] | 9 |

Para uma palavra de comprimento L, vale N(w) = 2^L + V(w), e 0 ≤ V(w) < 2^L. Assim, 2^L ≤ N(w) < 2^(L+1). Logo, ℓ(N(w)) = L. A representação canônica de N(w) recupera w com a sentinela.

~~~lean
def wordToNat (w : BinWord) : ℕ :=
  decodeBin (w ++ [true])
~~~

O teorema bin_wordToNat demonstra que bin (wordToNat w) = w ++ [true]. O teorema log2_wordToNat demonstra que Nat.log2 (wordToNat w) = w.length.

A prova do primeiro é por indução estrutural. Para a lista vazia, a sentinela é o número 1. Para b :: bs, a hipótese de indução já recupera a cauda com a sentinela. Como essa cauda não é zero, a propriedade de representação binária permite acrescentar o bit b à frente. O segundo teorema compara o comprimento de bin N(w) com o comprimento de w mais um.

**Atenção:** acrescentar a sentinela no início da lista não é a mesma construção. O início é o lado menos significativo.

## 5. Etapa C: os expoentes precisam de poucos bits

Se n > 0 e p^e divide n, então p^e ≤ n. Como p é primo, p ≥ 2. Logo:

    2^e ≤ p^e ≤ n.

Aplicando log₂ inteiro:

    e ≤ ℓ(n).

Quando n = N(w), ℓ(n) = L. Portanto, cada expoente é no máximo L. Essa é a passagem essencial: embora n possa ser muito grande, os expoentes são limitados pelo comprimento da palavra.

Exemplo: se L = 64, n está entre 2^64 e 2^65 − 1. Nenhum expoente de um primo em sua fatoração ultrapassa 64. Para representar um expoente positivo até 64 bastam no máximo 7 bits (pois 64 = 2^6). O zero tem representação canônica vazia.

## 6. Etapa D: por que não concatenar diretamente os expoentes?

Em little-endian, bin(1) = [1], bin(2) = [0,1], bin(5) = [1,0,1], bin(0) = [].

As listas de expoentes [1,2] e [5,0] produzem a mesma concatenação simples: 101. Conhecer a quantidade de expoentes não basta para separar os bits.

O código bar usa 0 como marca de continuação e 1 como marca de parada. Cada bit de dados é antecedido de um 0. O 1 terminal só é lido quando o parser espera uma marca.

~~~lean
def bar : BinWord → BinWord
  | [] => [true]
  | b :: bs => false :: b :: bar bs
~~~

| Entrada | Código bar |
|---|---|
| ε | 1 |
| 0 | 001 |
| 1 | 011 |
| 01 | 00011 |
| 11 | 01011 |

Como cada bit custa dois e há uma parada, |bar(u)| = 2|u|+1. O parser decodeBar retorna Option (BinWord × BinWord): some (dados, resto) se a leitura for bem-sucedida, ou none se for inválida. Assim não é necessário adivinhar a fronteira entre códigos.

O resultado decisivo é decodeBar_append:

    decodeBar (bar w ++ rest) = some (w, rest).

A igualdade vale para qualquer resto. Isso permite decodificar uma sequência de expoentes sem consumir por engano o início do próximo. Na indução, o caso vazio lê a marca de parada; o caso cons lê a marca 0 e o bit de dados, e usa a hipótese de indução sobre o restante.

## 7. Etapa E: exemplo completo de codificação e decodificação

Fixe P = {2,3,5}, enumerado nessa ordem, e w = [0,0,0,1,0], com L = 5.

1. V(w) = 8.
2. Acrescentar 1 ao final dá [0,0,0,1,0,1], cujo valor é 40.
3. Fatorar 40 = 2³ × 3⁰ × 5¹.
4. Extrair os expoentes [3,0,1].
5. Converter cada expoente em little-endian: [1,1], [], [1].
6. Aplicar bar: 01011, 1, 011.
7. Concatenar: 010111011. A fita tem 9 bits.

Para decodificar, leia três códigos. O primeiro consome 01011, o segundo 1, o terceiro 011. Os expoentes recuperados são 3,0,1. O produto de potências dá 40. A representação binária canônica é [0,0,0,1,0,1]. Remover o último bit recupera [0,0,0,1,0].

Este exemplo **não comprime**: 9 > 5. Ele ilustra corretude, não redução de tamanho. A compressão só é garantida pela cota quando o comprimento original ultrapassa a cota, sob a hipótese de suporte contido em P.

~~~lean
def primeEncode (ps : List ℕ) (w : BinWord) : BinWord :=
  encodeExponents (extractExponents ps (wordToNat w))

def decodePrimeWord
    (ps : List ℕ) (tape : BinWord) : BinWord :=
  match decodeExponents ps.length tape with
  | some (es, []) =>
    let n := reconstructFromExponents ps es
    (bin n).reverse.tail.reverse
  | _ => []
~~~

Leia primeEncode da direita para a esquerda: transformar palavra em número, extrair expoentes, codificá-los. O decodificador lê exatamente ps.length expoentes e exige que a fita seja totalmente consumida. reverse.tail.reverse retira o último bit: reverte, remove o primeiro, reverte novamente.

O retorno [] em caso de erro torna o decodificador total; não significa que ele seja um validador estrito de todos os códigos. Palavras de comprimento zero, inclusive, podem ser produzidas por essa saída de fallback. A propriedade demonstrada é uma direção de corretude, não a caracterização exata de todos os programas ou saídas.

## 8. Etapa F: da fita à complexidade

Um DescriptionMethod possui um campo run que recebe uma fita binária e produz uma Computation do objeto. O projeto fixa a lista de primos no método.

~~~lean
def primeDescriptionMethod
    (ps : List ℕ) : DescriptionMethod BinWord where
  run tape := Computation.pure (decodePrimeWord ps tape)
~~~

Computation.pure representa a obtenção daquele resultado no tipo de computação da biblioteca. Não é uma afirmação de que fatorar ou decodificar custa tempo constante.

A complexidade K_D(w) é o tamanho da menor fita que produz w para D. Se nenhuma fita produzir w, vale ∞. A função ecomplexity usa ℕ∞, não apenas ℕ.

Um programa válido de 9 bits prova K_D(w) ≤ 9. Não prova K_D(w) = 9, pois pode existir outro programa menor. O método D_P está fixado antes de escolher w. A lista P não é transmitida na fita porque já faz parte desse método. Se fosse considerada complexidade relativa a uma máquina universal, seria preciso justificar a simulação e seu custo; o projeto não faz essa transferência.

### Incompressibilidade por contagem

Para L = 3, há oito palavras de comprimento 3. As fitas mais curtas são ε, 0, 1, 00, 01, 10, 11: sete possibilidades. Mesmo que todas produzissem palavras distintas de comprimento 3, sobraria uma sem descrição mais curta. Portanto, existe w de comprimento 3 com K_D(w) ≥ 3.

A biblioteca oferece exists_length_eq_le_ecomplexity, que é especializada em exists_incompressible_word. Esse argumento não identifica a palavra nem exige computabilidade da função complexidade.

## 9. Etapa G: a cota uniforme

Cada expoente e é no máximo L. Sua representação binária tem comprimento no máximo ℓ(L)+1. O código bar duplica esse comprimento e acrescenta um bit:

    |bar(bin e)| ≤ 2(ℓ(L)+1)+1 = 2ℓ(L)+3.

Há k expoentes. Portanto:

    |E_P(w)| ≤ k(2ℓ(L)+3) = B_P(L).

A desigualdade do comprimento vale para a fita construída a partir de uma lista de primos, mesmo que P não contenha todos os fatores. Mas para concluir K_{D_P}(w) ≤ |E_P(w)|, é preciso que essa fita produza w. A condição S_{N(w)} ⊆ P garante exatamente isso.

**Não confundir cota com tamanho real.** O código de e=0 tem um bit, embora a cota uniforme seja pelo menos três. A cota é propositalmente conservadora.

## 10. Os oito novos teoremas, em ordem lógica

| Declaração em SmoothNumberComplexity.lean | Tradução do propósito |
|---|---|
| reconstruct_extract_eq_self_of_support_subset | Recuperar n se P contiver seu suporte |
| decodePrimeWord_encode_of_support_subset | Recuperar w sob a mesma condição |
| primeDescriptionMethod_produces_of_support_subset | A fita construída é uma descrição válida para D_P |
| ecomplexity_le_primeDescriptionBound | Complexidade relativa não supera B_P(L) |
| exists_prime_factor_outside_of_high_complexity | Se ultrapassar B_P(L), há fator primo fora de P |
| encard_smooth_words_lt | Limitar a quantidade de palavras de comprimento L com suporte em P |
| exists_word_with_prime_factor_outside | Quando B_P(L) < L, existe uma palavra com um fator externo |
| exists_prime_outside_finset_by_incompressibility | Qualquer conjunto finito de primos deixa algum primo de fora |

### A contrapositiva, sem mistério

Se todos os fatores pertencem a P, então a complexidade é no máximo B. Portanto, se a complexidade é maior que B, não é verdade que todos os fatores pertencem a P.

Suponha por absurdo que não exista primo divisor fora de P. Todo elemento do suporte é um primo divisor, logo está em P. Isso torna válida a cota de complexidade, contrariando a hipótese de que ela foi ultrapassada.

Em Lean, o primeiro by_contra nega a conclusão existencial; o segundo by_contra supõe que um elemento do suporte não está em P. A contradição interna fornece a inclusão do suporte. A contradição externa vem de not_lt_of_ge.

A complexidade pode ser infinita neste argumento. Isso é compatível com um método especializado que não produz todas as palavras; não se está afirmando que essas palavras tenham alta complexidade universal.

### A contagem de palavras suaves

Um inteiro positivo é y-suave quando todos os seus fatores primos são ≤ y. Aqui P pode ser qualquer conjunto finito, inclusive um conjunto que não contém todos os primos menores que seu maior elemento. S_{P,L} contém exatamente as palavras de comprimento L cujo número associado tem suporte contido em P.

Cada palavra em S_{P,L} tem complexidade ≤ B_P(L). Logo, tem complexidade < B_P(L)+1. Complexitylib prova que há menos de 2^r objetos de complexidade < r. Substituindo r por B_P(L)+1:

    |S_{P,L}| < 2^(B_P(L)+1).

Por que somar um? Porque a primeira desigualdade permite igualdade com B. O teorema da biblioteca usa estritamente menor que r.

Exemplo: P = {2,3} e L = 64. ℓ(64)=6, então B=2(12+3)=30. O limite é menos de 2^31 palavras de um universo de 2^64. Dividindo por 2^64, a proporção é menor que 2^-33.

No código, h_subset estabelece que smoothWords P L é subconjunto das palavras cuja complexidade é < B+1. Set.encard_le_encard aplica a monotonicidade de cardinalidade. O teorema encard_setOf_ecomplexity_lt da biblioteca termina a prova.

**Limitação importante:** não se trata de uma cota ótima. Uma contagem direta de vetores de k expoentes entre 0 e L fornece a cota (L+1)^k, que pode ser melhor. Mathlib também tem teoremas aritméticos sobre números suaves. O valor do resultado está na derivação formal pela interface de complexidade, não em superar a teoria clássica. O projeto não formalizou a comparação com a contagem direta.

## 11. Etapa H: por que sempre existe L suficientemente grande?

Fixe k. A cota B_P(L)=k(2ℓ(L)+3) cresce muito mais lentamente que L. No Lean foi escolhido um valor explícito, para evitar a necessidade de uma prova com limites reais:

    L = 2^(4k+4).

Como ℓ(L)=4k+4, B_P(L)=k(8k+11). Para provar que B_P(L)<L, usa-se:

    (k+1)(8k+11) ≤ 2^(4k+4).

Base k=0: 11 ≤ 16.

Passo indutivo: ao aumentar k em um, cada um dos dois fatores do lado esquerdo cresce no máximo duas vezes. O produto cresce no máximo quatro vezes, enquanto o lado direito cresce dezesseis vezes. A hipótese de indução permanece válida. Como k < k+1 e 8k+11 > 0, vem a desigualdade estrita desejada.

Para k=2: L=4096 e B_P(L)=2(24+3)=54. Não é o menor L possível; é apenas uma escolha que satisfaz a desigualdade. A formalização não tenta alocar uma lista de 4096 bits nem executa um algoritmo de busca por uma palavra incompressível.

A prova usa omega para relações lineares, ring para a identidade de multiplicação, pow_add para expoentes e monotonicidade para as desigualdades.

## 12. Etapa I: a aplicação à infinitude dos primos

Fixe um conjunto finito P de primos. Escolha L com B_P(L)<L. A incompressibilidade garante uma palavra w com |w|=L e K_{D_P}(w)≥L. Consequentemente, K_{D_P}(w)>B_P(L). O teorema da contrapositiva fornece um primo p que divide N(w) e que não pertence a P.

Se o conjunto de todos os primos fosse finito, poderíamos tomá-lo como P. O primo externo pertenceria e não pertenceria ao conjunto de todos os primos. Contradição.

O teorema original prova diretamente a cadeia:

    L ≤ K_{D_P}(w) ≤ |E_P(w)| ≤ B_P(L) < L.

A extensão mantém a prova original e demonstra o resultado de fuga do conjunto finito sem chamá-la.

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

Leia a prova como uma sequência de objetos e evidências:

- obtain ⟨L,hL⟩ abre uma proposição existencial e fornece L e a prova de sua propriedade.
- have h_length dá nome à desigualdade na notação usada pela extensão.
- simpa only desdobra primeDescriptionBound e reaproveita hL.
- obtain ⟨w,hw,p,hp,hdvd,hnot⟩ extrai a palavra, sua igualdade de comprimento, o primo e as propriedades.
- exact ⟨p,hp,hnot⟩ entrega o testemunho e a conjunção exigida pelo objetivo.

A divisibilidade hdvd é usada para estabelecer uma conclusão mais forte no lema intermediário, mas não precisa aparecer na conclusão final.

## 13. Como ler um teorema Lean durante a apresentação

~~~lean
theorem ecomplexity_le_primeDescriptionBound
    (P : Finset ℕ) (w : BinWord)
    (h_primes : ∀ p ∈ P, Nat.Prime p)
    (h_support : (wordToNat w).factorization.support ⊆ P) :
    (primeDescriptionMethod P.toList).ecomplexity w ≤
      (primeDescriptionBound P w.length : ℕ∞) := by
~~~

Leia primeiro a assinatura, não o corpo. Os argumentos são dados e hipóteses: P, w, uma prova de que todos os elementos de P são primos, uma prova de inclusão do suporte. Após os dois-pontos vem o objetivo. O corpo da prova constrói um termo desse tipo.

| Construção | O que faz |
|---|---|
| def | Define um objeto ou função |
| theorem | Declara e demonstra uma proposição |
| intro | Introduz hipótese ou variável universal |
| have | Estabelece resultado intermediário |
| obtain | Decompõe existência, conjunção ou estrutura |
| rw | Reescreve por uma igualdade ou equivalência adequada |
| simp / simpa | Simplifica e, em simpa, tenta concluir a meta com o resultado fornecido |
| induction | Divide a prova em casos indutivos |
| change | Mostra a meta em forma definicionalmente igual, mais explícita |
| by_contra | Supõe a negação do objetivo para derivar False |
| exact | Entrega uma prova da meta |
| omega / ring | Táticas de aritmética linear / identidades polinomiais |

O cast para ℕ∞ não altera o valor do comprimento natural; ele o representa no mesmo domínio da complexidade. ENat.natCast_le_natCast e ENat.natCast_lt_natCast relacionam as duas ordens.

## 14. O que foi verificado e o que não foi

Os três módulos matemáticos originais e o módulo novo foram compilados no ambiente fixado pelo projeto. A compilação integral reportou 4.071 jobs. A auditoria original inspecionou 9.170 declarações. Oito auditorias adicionais foram aprovadas; a contagem do teorema final da extensão foi 9.177.

A auditoria percorre referências a declarações, inclusive tipos e corpos disponíveis, verificando nomes proibidos e dependências exigidas. Usa uma lista de axiomas autorizados: propext (extensionalidade de proposições), Classical.choice (escolha clássica) e Quot.sound (igualdade em quocientes). O coletor de axiomas do Lean confirmou apenas esses três nos nove alvos. Não houve sorryAx.

O controle positivo é importante: se a auditoria for executada sobre a prova existente da Mathlib, deve detectar Nat.exists_infinite_primes. Assim ela demonstra que consegue reconhecer ao menos aquela dependência transitiva conhecida.

Não se deve afirmar que a prova é livre de axiomas, que não usa Mathlib, ou que a auditoria prova independência lógica de todas as possíveis formulações equivalentes. A política de dependências é finita. As contagens por teorema se sobrepõem e não devem ser somadas.

## 15. Roteiro de 15 minutos

O objetivo não é ler oito teoremas no telão. O tempo deve ser utilizado para explicar a ideia que os conecta. Este roteiro é independente do arquivo de apresentação antigo; os slides precisam ser alinhados à versão atual.

| Intervalo | Conteúdo | O que não fazer |
|---|---|---|
| 0:00–1:00 | Problema, motivação e contribuição | Não afirmar descoberta matemática |
| 1:00–2:40 | Complexidade relativa e contagem 8 contra 7 | Não apresentar universalidade em detalhe |
| 2:40–4:00 | Sentinela e suporte primo | Não detalhar a indução inteira |
| 4:00–6:10 | Exemplo de 40, expoentes e código bar | Não percorrer todo o parser |
| 6:10–8:10 | Cota B_P(L) e validade da descrição | Não confundir cota com tamanho exato |
| 8:10–10:00 | Contrapositiva e contagem de palavras suaves | Não tratar a cota como ótima |
| 10:00–11:40 | Escolha de L e infinitude dos primos | Não expandir toda a indução de crescimento |
| 11:40–13:00 | Arquitetura Lean e auditoria | Não ler o código da auditoria |
| 13:00–14:00 | Resultados, limitações e conclusão | Não prometer o teorema dos números primos |
| 14:00–15:00 | Margem para transições ou imprevistos | Não iniciar uma seção adicional |

O texto do artigo permanece acadêmico; na exposição oral, use a notação apenas depois de explicar a ideia em palavras. Uma boa transição para a extensão é: “Não precisamos que P contenha todos os primos. Precisamos apenas que ele contenha os fatores do número que desejamos representar.”

## 16. Arguição simulada

Tente responder sem olhar as respostas. O objetivo é conseguir explicar a razão de cada etapa, e não reproduzir frases decoradas.

**1. Por que usar complexidade de Kolmogorov se Euclides já provou o resultado?**  
O objetivo não é obter a prova mais curta da infinitude. É formalizar um método de incompressibilidade que liga fatoração a descrições binárias e permite derivar outros resultados de modo reutilizável.

**2. Qual a diferença entre um novo resultado matemático e uma nova formalização?**  
O primeiro estabelece algo que não se conhecia matematicamente. A segunda traduz uma construção em definições e provas verificadas por um assistente. A contribuição reivindicada aqui é formal; não há prova de pioneirismo nem de uma nova cota assintótica.

**3. Por que P deve ser escolhido antes de w?**  
A incompressibilidade vale relativamente a um método fixo. Se o método puder mudar para cada palavra, poderá incorporar informação sobre ela e a contagem não fornece a mesma conclusão.

**4. Por que o suporte local é suficiente?**  
Os fatores fora do suporte têm expoente zero. Todos os fatores não triviais estão em P. Logo o produto sobre P coincide com a fatoração completa.

**5. Por que a cota não implica que toda palavra seja compressível?**  
O comprimento da fita é limitado, mas a fita só é garantidamente válida quando o suporte está contido em P. Além disso, a cota pode ser maior ou igual a L.

**6. O que aconteceria se a sentinela fosse removida da construção?**  
Palavras distintas com zeros redundantes no lado mais significativo poderiam ter o mesmo número associado; a recuperação de todas as palavras falharia.

**7. Por que não usar um separador binário simples?**  
Um separador pode coincidir com dados. O código bar distingue dados e controle pelo estado do parser e permite provar a recuperação do sufixo.

**8. Por que o zero é codificado por um bit?**  
bin 0 é vazia, mas bar da lista vazia é a marca de parada [true]. Assim a presença de um expoente zero continua explícita.

**9. Por que a complexidade pode ser infinita?**  
O método é especializado e pode não produzir determinada palavra a partir de nenhuma fita. O infimum vazio em ℕ∞ é infinito. Não se trata de complexidade universal.

**10. Por que o limite de cardinalidade contém +1 no expoente?**  
A cota é ≤ B. A contagem da biblioteca requer < r. Escolher r=B+1 transforma a desigualdade não estrita em estrita.

**11. O limite é melhor que os de teoria dos números?**  
Não foi demonstrado que seja. A contagem direta dos expoentes já fornece outra cota, e as bibliotecas têm limites aritméticos. O mérito está em verificar o caminho que passa pela complexidade relativa.

**12. A prova de infinitude usa circularmente a infinitude da Mathlib?**  
Os alvos auditados não alcançaram os nomes proibidos, e as verificações positivas encontraram fatoração e incompressibilidade. Isso é evidência sobre as dependências do argumento no ambiente fixado, não um certificado de independência lógica absoluta.

**13. Por que a prova precisa de Classical.choice?**  
O coletor registra as dependências transitivas das bibliotecas e da prova. A existência de objetos e as operações clássicas sobre conjuntos podem recorrer à escolha. A demonstração usa os axiomas clássicos autorizados; não é apropriado atribuir cada ocorrência a uma linha específica sem examinar a cadeia.

**14. O trabalho calcula um novo primo de forma eficiente?**  
Não. A existência de uma palavra incompressível é um resultado existencial. A prova estabelece a existência de um fator externo, mas não um algoritmo eficiente para identificá-lo.

**15. Por que não formalizar também o Teorema dos Números Primos?**  
Esse é outro problema matemático, com exigências muito maiores. A formalização atual estabelece os limites descritos e a infinitude, não uma distribuição assintótica dos primos.

## 17. Exercícios de domínio

Responda primeiro por conta própria.

1. Em little-endian, calcule N([0,1,0]) e mostre a recuperação da palavra.
2. Dado P={2,3,5,7}, calcule os expoentes de 84, suas codificações e a fita concatenada.
3. Para L=16 e k=3, calcule B_P(L). A cota garante compressão estrita?
4. Para L=128 e k=3, calcule B_P(L) e o limite de proporção de palavras suaves.
5. Prove em linguagem natural o teorema de fator externo a partir da cota de complexidade.
6. Explique em uma frase a função de cada um dos oito novos teoremas.
7. Mostre por que o comprimento de bar é 2|u|+1 por indução.
8. Explique por que o teorema de existência fora de P implica a infinitude.
9. Leia o corpo de encard_smooth_words_lt e explique h_subset, hw_length, hw_support e h_upper.
10. Explique a diferença entre a prova matemática, a verificação do kernel e a auditoria metaprogramática.

### Respostas para conferir depois

1. V=2; L=3; N=8+2=10; bin(10)=[0,1,0,1]; retirar a sentinela recupera [0,1,0].
2. 84=2²×3×7; expoentes [2,1,0,1]. bin(2)=[0,1] gera 00011; bin(1) gera 011; bin(0) gera 1; bin(1) gera 011. Fita 00011 011 1 011 (sem espaços, 12 bits).
3. ℓ(16)=4; B=3(8+3)=33. Não: 33≥16.
4. ℓ(128)=7; B=3(14+3)=51. Cardinalidade <2^52 e proporção <2^-76.
5. Se não houvesse fator fora de P, o suporte estaria contido em P e a cota seria válida, em contradição com complexidade superior a B.
6. Consulte a tabela da seção 10 e tente explicar a conexão entre as linhas sem decorar os nomes.
7. Para ε, o comprimento é 1. Cada novo bit acrescenta exatamente duas posições ao código; a hipótese de indução fornece a expressão para a cauda.
8. Se todos os primos formassem um conjunto finito, o resultado forneceria um primo fora do conjunto de todos os primos.
9. h_subset é a inclusão no conjunto de objetos de baixa complexidade; hw_length substitui |w| por L; hw_support permite aplicar a cota; h_upper fornece K≤B, que é fortalecido para K<B+1.
10. A prova estabelece a proposição; o kernel verifica o termo de prova; a auditoria inspeciona quais declarações e axiomas aparecem transitivamente.

## 18. Checklist de preparação

- [ ] Explicar o problema e a contribuição em uma frase.
- [ ] Fazer o exemplo de 40 do início ao fim sem consultar.
- [ ] Derivar e≤L e B_P(L).
- [ ] Explicar o argumento de contagem sem recorrer a detalhes da biblioteca.
- [ ] Justificar a condição de suporte restrito.
- [ ] Derivar a contrapositiva e a cota de cardinalidade, incluindo o +1.
- [ ] Explicar a escolha de L e a conclusão de infinitude.
- [ ] Distinguir descrição válida, cota, menor descrição e complexidade infinita.
- [ ] Explicar o que a auditoria verifica e suas limitações.
- [ ] Treinar uma apresentação cronometrada de 14 minutos, sem ler o texto.
- [ ] Responder às perguntas da seção 16 sem consultar.
- [ ] Conferir a versão do artigo, dos slides e do código antes da entrega.

Prioridade: dominar as etapas A–I e os resultados centrais antes de memorizar comandos específicos de Lean. Se houver pouco tempo, leia o corpo de primeEncode, decodePrimeWord, ecomplexity_le_primeDescriptionBound, encard_smooth_words_lt e exists_prime_outside_finset_by_incompressibility no repositório. São as peças mais importantes para defender a contribuição.
