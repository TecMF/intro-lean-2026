# 2. Lógica, programação funcional e provas no Lean

[Voltar ao índice](README.md) · [Anterior](01_fundamentos_matematicos.md) · [Próximo](03_basic.md)

Este capítulo é uma introdução prática. Os exemplos marcados como exercícios são novos exemplos pedagógicos, não arquivos do projeto. Execute-os em um arquivo de estudo separado, sem alterar os módulos validados.

## 2.1. O que um assistente de provas verifica?

Uma demonstração matemática é uma sequência de justificativas que transforma hipóteses em uma conclusão. Um assistente de provas exige que essas justificativas sejam expressas em uma linguagem precisa. Lean 4 é simultaneamente uma linguagem de programação funcional e um assistente de provas.

Uma ideia fundamental é a correspondência entre proposições e tipos: uma proposição P pode ser vista como um tipo, e uma prova de P é um termo que habita esse tipo. O kernel confere se o termo apresentado tem o tipo esperado.

Por exemplo, em:

~~~lean
example : 2 + 3 = 5 := by
  rfl
~~~

a proposição é a igualdade. O trecho by rfl constrói uma prova porque ambos os lados se reduzem ao mesmo natural. O Lean não está simplesmente aceitando uma frase que parece verdadeira.

No projeto, def declara funções (como bar); theorem declara proposições provadas (como length_bar). Uma função pode ser definida antes de demonstrarmos sua corretude. A existência de um programa que executa não garante que ele satisfaça a especificação.

## 2.2. Ambiente para estudar sem afetar o projeto

A partir do diretório KolmogorovPrimes, execute:

~~~bash
lake build
lake env lean KolmogorovPrimes/DependencyAudit.lean
~~~

Para experimentar código, crie um arquivo local Estudo.lean no diretório do projeto, sem incluí-lo no commit de entrega. Comece com:

~~~lean
import KolmogorovPrimes.SmoothNumberComplexity

open KolmogorovPrimes
open Cslib
open Cslib.Kolmogorov

#check wordToNat
#print decodePrimeWord
#check encard_smooth_words_lt
#print axioms encard_smooth_words_lt
#eval wordToNat [false, true, false]
~~~

#check exibe o tipo de uma expressão; #print mostra uma declaração; #eval avalia uma expressão computável; #print axioms informa dependências axiomáticas transitivas. No VS Code com extensão Lean, coloque o cursor após uma tática para ver as hipóteses e a meta no InfoView.

Se um erro surgir no arquivo de estudo, não altere o código validado. Use o erro para entender tipos, nomes e hipóteses. Os exemplos deste guia foram escritos para estudo e não foram executados neste ambiente; os trechos dos módulos reais correspondem ao código do repositório.

## 2.3. Tipos, funções e listas

~~~lean
#check (3 : ℕ)
#check true
#check ([true, false] : List Bool)

def dobro (n : ℕ) : ℕ :=
  2 * n

def soma (a b : ℕ) : ℕ :=
  a + b
~~~

A anotação (n : ℕ) introduz n do tipo natural. O tipo após os dois-pontos é o retorno. O símbolo := introduz o corpo. A aplicação de função usa espaço, não vírgulas e parênteses obrigatórios: soma 2 3.

Uma função do tipo ℕ → ℕ recebe um natural e retorna outro. ℕ → ℕ → ℕ é associada à direita: recebe um natural e retorna uma função que recebe outro. Isso permite aplicar parcialmente uma função.

Uma lista é uma estrutura indutiva: ou vazia [], ou cabeça :: cauda. Exemplos:

~~~lean
#eval [1, 2, 3].length
#eval [1, 2] ++ [3, 4]
#eval [1, 2, 3].map (fun n => n * n)
#eval [1, 2, 3].prod
~~~

Os resultados esperados são 3, [1,2,3,4], [1,4,9] e 6. map aplica a função a cada elemento sem alterar o comprimento. prod multiplica os elementos, com produto vazio 1. ++ concatena listas; :: acrescenta um elemento no início. fun n => n*n é uma função anônima.

A notação de ponto x.f pode ser usada para aplicar uma função ao argumento apropriado; por exemplo w.length é List.length w.

## 2.4. Recursão e casamento de padrões

~~~lean
def conta : List ℕ → ℕ
  | [] => 0
  | _ :: xs => 1 + conta xs
~~~

A função conta tem dois casos: lista vazia, resultado zero; lista não vazia, resultado um mais a contagem da cauda. A chamada recursiva opera sobre uma lista menor. O Lean pode verificar a terminação estrutural.

Para conta [5,8], o cálculo é 1+conta [8]=1+1+conta []=2.

A notação match permite escolher um caso:

~~~lean
def primeira (xs : List ℕ) : Option ℕ :=
  match xs with
  | [] => none
  | x :: _ => some x
~~~

Option α permite representar um resultado de tipo α (some valor) ou ausência de resultado (none). O parser decodeBar utiliza Option (BinWord × BinWord): quando bem-sucedido retorna dois valores, a palavra e o sufixo. O símbolo × em um tipo significa produto cartesiano, isto é, par. O código evita tratar falha de parsing como se fosse um resultado válido.

## 2.5. Proposições, quantificadores e conectivos

| Matemática | Lean | Interpretação |
|---|---|---|
| P implica Q | P → Q | de uma prova de P obtém-se uma de Q |
| P e Q | P ∧ Q | ambas são verdadeiras |
| P ou Q | P ∨ Q | pelo menos uma |
| não P | ¬ P | P → False |
| P se e somente se Q | P ↔ Q | as duas implicações |
| para todo x | ∀ x, P x | P vale para qualquer x |
| existe x | ∃ x, P x | há um testemunho e prova de sua propriedade |

Uma prova de P∧Q pode ser construída com ⟨hP,hQ⟩; h.1 e h.2 extraem as partes. Uma prova de ∃ n, n>3 pode ser ⟨4, prova de 4>3⟩.

~~~lean
example (P Q : Prop) (hP : P) (hQ : Q) : P ∧ Q :=
  ⟨hP, hQ⟩

example (P Q : Prop) (h : P ∧ Q) : Q :=
  h.2

example : ∃ n : ℕ, n > 3 := by
  exact ⟨4, by decide⟩
~~~

Para uma implicação A→B, a tática intro hA assume A e deixa B como meta:

~~~lean
example (P : Prop) : P → P := by
  intro h
  exact h
~~~

Uma equivalência h : P↔Q fornece h.mp : P→Q e h.mpr : Q→P. Pense em mp como ir da esquerda à direita e mpr como voltar. No projeto, Finset.mem_toList.mp transforma pertinência em lista em pertinência ao conjunto; ENat.natCast_le_natCast.mpr leva uma desigualdade natural para ℕ∞. Não troque as direções por tentativa aleatória; leia o tipo com #check.

Uma proposição universal como ∀ p ∈ P, Nat.Prime p abrevia ∀ p, p∈P → Nat.Prime p. Se temos h_primes e um p com hp : p∈P, então h_primes p hp prova que p é primo.

A expressão S⊆P é uma proposição universal sobre pertinência. Para prová-la, pode-se escrever intro p hp e demonstrar p∈P. Essa forma aparece na reconstrução e na contagem.

## 2.6. O estado de uma prova

Considere:

~~~lean
example (a b c : ℕ) (hab : a ≤ b) (hbc : b < c) :
    a < c := by
  exact lt_of_le_of_lt hab hbc
~~~

O contexto contém a,b,c e duas provas. A meta, indicada por ⊢ no InfoView, é a<c. lt_of_le_of_lt recebe as duas desigualdades e retorna exatamente o tipo da meta.

Uma forma alternativa introduz um fato intermediário:

~~~lean
example (a b c : ℕ) (hab : a ≤ b) (hbc : b < c) :
    a < c := by
  have h : a < c := lt_of_le_of_lt hab hbc
  exact h
~~~

have não é uma suposição gratuita. É uma declaração local cujo corpo deve ser uma prova. Quando escreve have h : P := by, surge uma meta adicional P; só depois de resolvê-la o restante da prova pode usar h.

## 2.7. Táticas essenciais com exemplos

| Tática | Finalidade |
|---|---|
| exact h | fecha a meta com uma prova do tipo exigido |
| apply f | usa a conclusão de f para reduzir a meta às premissas |
| intro x | introduz variável ou hipótese |
| have h : P := ... | estabelece um lema local |
| obtain ⟨x,h⟩ := hex | decompõe uma existência ou estrutura |
| rcases ... with ... | separa casos ou extrai componentes |
| rw [h] | reescreve usando igualdade/equivalência |
| rw [← h] | reescreve na direção inversa |
| rw [h] at hx | reescreve uma hipótese local, não a meta |
| unfold f | expande a definição f |
| change P | altera a apresentação da meta para uma forma definicionalmente igual |
| rfl | prova igualdade por redução definicional |
| simp [f] | simplifica com lemas e expansão de f |
| simp only [...] | restringe a simplificação aos lemas indicados |
| simpa [...] using h | simplifica a meta e a prova h para fazê-las coincidir |
| decide | resolve uma proposição decidível por cálculo, quando aplicável |
| omega | resolve muitos problemas de aritmética linear inteira/natural |
| ring | verifica identidades polinomiais em estruturas adequadas |
| induction | prova por indução e disponibiliza a hipótese indutiva |
| classical | disponibiliza princípios clássicos e instâncias de decidibilidade |
| by_contra h | assume a negação da meta e busca False |

Exemplos de reescrita e direção:

~~~lean
example (a b : ℕ) (h : a = b) : a + 1 = b + 1 := by
  rw [h]

example (a b : ℕ) (h : a = b) : b + 1 = a + 1 := by
  rw [← h]

example (a b : ℕ) (h : a = b) :
    a * 2 = b * 2 :=
  congrArg (fun x => x * 2) h
~~~

congrArg aplica a mesma função aos dois lados de uma igualdade. Se xs=ys, então List.length xs=List.length ys. O projeto usa isso para transformar uma igualdade entre listas em uma igualdade aritmética.

Exemplo de decomposição existencial:

~~~lean
example (h : ∃ n : ℕ, n = 3) : ∃ m : ℕ, m + 1 = 4 := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, by rw [hn]⟩
~~~

O padrão ⟨w,hw,p,hp,hdvd,hnot⟩ no teorema final da extensão decompõe uma existência e conjunções aninhadas. A ordem acompanha a estrutura lógica da conclusão.

### Contradição e contrapositiva

Uma prova por contradição assume a negação da tese e demonstra False. Para provar que não ocorre A, basta assumir A e produzir uma contradição; para provar uma proposição arbitrária por contradição, o Lean usa lógica clássica quando necessário.

~~~lean
example (a b : ℕ) (h1 : a ≤ b) (h2 : b < a) : False := by
  exact (not_lt_of_ge h1) h2
~~~

not_lt_of_ge h1 transforma a≤b em ¬(b<a), que aplicada a h2 retorna False.

A contrapositiva de A→B é ¬B→¬A. O projeto usa: suporte contido ⇒ K≤B; logo K>B ⇒ suporte não contido. Negar a inclusão equivale, em lógica clássica, a existir um elemento do suporte fora de P.

### Blocos calc

~~~lean
example (a b c : ℕ) (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  calc
    a ≤ b := h1
    _ ≤ c := h2
~~~

Cada linha tem sua própria justificativa. O sublinhado _ representa o lado anterior. O Lean combina as relações por transitividade. A prova de crescimento usa calc porque as várias desigualdades não são todas tratáveis por uma única tática linear.

## 2.8. Indução: a técnica mais importante dos módulos

A indução natural prova uma proposição P(n) para todo n se provar P(0) e, para qualquer k, P(k)→P(k+1). A analogia dos dominós é útil: primeiro derruba-se o dominó inicial; depois prova-se que qualquer dominó derruba o seguinte.

A indução sobre listas tem caso [] e caso b::bs, com hipótese de indução para bs. Não é suficiente mostrar exemplos concretos: a hipótese é arbitrária, não uma lista particular.

~~~lean
theorem conta_eq_length (xs : List ℕ) : conta xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [conta, ih, Nat.add_comm]
~~~

No caso cons, ih é conta xs=xs.length. O lado esquerdo se expande para 1+conta xs e o direito para xs.length+1. A hipótese e a comutatividade fecham a igualdade.

No projeto:
- decodeBin_bin usa indução binária em um natural, não a indução por sucessor.
- bin_wordToNat, length_bar, decodeBar_append e reconstrução usam indução de listas.
- decodeExponents_encode usa indução nos expoentes.
- length_encodeExponents_le usa hipótese indutiva condicionada a todos os expoentes da cauda respeitarem a cota.
- compression_growth_aux usa indução no número k de primos.

## 2.9. Finset, Set, funções de suporte finito e ℕ∞

Um Set α é representado por uma propriedade de elementos α. Por exemplo {p : ℕ | Nat.Prime p}. Não se exige uma lista de todos os elementos. Finset α é um conjunto finito que pode ser enumerado. A partir de uma prova de finitude de um Set, hfinite.toFinset fornece sua versão finita. O código original usa essa operação sob uma hipótese de contradição.

A função Nat.factorization n é uma função de suporte finito; n.factorization p retorna o expoente. n.factorization.support retorna o conjunto finito dos índices com valor não zero. Finsupp.notMem_support_iff relaciona não pertencer ao suporte com valor zero.

ℕ∞ (ENat) permite naturais e ∞. A complexidade da biblioteca tem esse tipo. O comprimento de uma fita, por outro lado, tem tipo ℕ. Para compará-los, o código faz a coerção (m : ℕ∞). Não se trata de alterar a grandeza matemática: é inserir um valor finito em um tipo maior. As equivalências ENat.natCast_le_natCast e ENat.natCast_lt_natCast transportam a ordem. Use .mpr para subir de ℕ a ℕ∞ e .mp para voltar, de acordo com o tipo da equivalência.

O método encard mede cardinalidade estendida de um Set, podendo devolver ∞ se o conjunto for infinito. No projeto, smoothWords P L é finito porque é subconjunto das palavras de comprimento L. A monotonicidade Set.encard_le_encard permite transferir cotas de conjuntos maiores a subconjuntos.

## 2.10. Como reconstruir uma demonstração em vez de decorar

A cada teorema, use este procedimento:

1. Leia os tipos de todos os parâmetros.
2. Separe dados de hipóteses e meta.
3. Escreva a proposição em português.
4. Faça um exemplo concreto.
5. Esboce a prova matemática sem Lean.
6. Identifique os lemas auxiliares necessários.
7. Leia uma tática por vez e anote o estado da meta.
8. Tente reproduzir a prova em arquivo separado, com outro nome ou example.

Não use sorry para afirmar uma demonstração concluída. Se quiser montar um exercício com metas abertas, faça isso em arquivo temporário e remova antes da entrega. A auditoria do projeto rejeita sorryAx.

## 2.11. Exercícios de Lean

A. Defina uma função que conta os bits de uma lista Bool e prove que o resultado é List.length.
B. Prove a transitividade de igualdade usando rw.
C. Dada h : ∃ x : ℕ, x = 2, prove ∃ y : ℕ, y+2=4.
D. Dadas h₁ : a≤b e h₂ : b<c, prove a<c.
E. Prove por indução que o comprimento de uma lista concatenada a [] permanece igual.
F. Explique por que a assinatura de decodeBar retorna Option de um par.
G. Determine se h.mp ou h.mpr é necessário para passar de Q a P quando h:P↔Q.

### Soluções de referência

~~~lean
def contaBitsEstudo : List Bool → ℕ
  | [] => 0
  | _ :: bs => 1 + contaBitsEstudo bs

example (w : List Bool) : contaBitsEstudo w = w.length := by
  induction w with
  | nil => rfl
  | cons b bs ih => simp [contaBitsEstudo, ih, Nat.add_comm]

example (a b c : ℕ) (h1 : a = b) (h2 : b = c) : a = c := by
  rw [h1, h2]

example (h : ∃ x : ℕ, x = 2) : ∃ y : ℕ, y + 2 = 4 := by
  obtain ⟨x, hx⟩ := h
  exact ⟨x, by rw [hx]⟩

example (a b c : ℕ) (h1 : a ≤ b) (h2 : b < c) : a < c := by
  exact lt_of_le_of_lt h1 h2

example (xs : List Bool) : (xs ++ []).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons b bs ih => simp
~~~

F. none representa falha; some (palavra,sufixo) representa sucesso e permite continuar a leitura dos próximos códigos. G. h.mpr.
