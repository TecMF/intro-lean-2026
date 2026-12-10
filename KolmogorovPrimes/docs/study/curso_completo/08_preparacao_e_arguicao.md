# 8. Preparação para a apresentação e a arguição

[Voltar ao índice](README.md) · [Anterior](07_auditoria.md)

Este capítulo não substitui o estudo dos anteriores. Serve para transformar a leitura em capacidade de explicar e reconstruir argumentos. O código, o artigo e os resultados devem ser apresentados com transparência sobre as bibliotecas utilizadas, as limitações e as contribuições efetivas.

## 8.1. O argumento inteiro, sem nenhuma tática

Considere um conjunto finito P de primos, com k elementos. O conjunto é fixado antes da escolha da palavra. Associe cada palavra w de comprimento L a N(w)=2^L+V(w). A sentinela garante que N(w)>0, que o comprimento original seja preservado e que ℓ(N(w))=L.

Quando todos os fatores primos de N(w) estão em P, os expoentes permitem recuperar o número. Cada expoente e satisfaz e≤L, pois 2^e≤p^e≤N(w). Assim cada expoente requer no máximo ℓ(L)+1 bits canônicos. Aplicando o código autodelimitado bar, o comprimento de cada código fica limitado por 2ℓ(L)+3. A fita com k códigos tem comprimento no máximo B_P(L)=k(2ℓ(L)+3).

A validade do decoder permite que essa cota seja transferida para a complexidade relativa a D_P: K_D_P(w)≤B_P(L). Se a complexidade superar a cota, algum fator primo do número associado estará fora de P.

Todas as palavras de comprimento L com suporte em P têm complexidade menor que B_P(L)+1. O princípio quantitativo da incompressibilidade limita sua quantidade por 2^(B_P(L)+1), de forma estrita. A desigualdade é uma consequência da teoria de descrição, não uma nova estimativa ótima de números suaves.

Finalmente, há um L com B_P(L)<L. A incompressibilidade garante uma palavra w de comprimento L com K_D_P(w)≥L>B_P(L). A consequência aritmética dá um primo fora de P. Como P era um conjunto finito arbitrário, os primos não podem ser todos contidos em um conjunto finito.

## 8.2. Exercício integrador 1 — faça a ida e a volta sem olhar

Considere a palavra little-endian w=[0,1,0,1,0] e P={2,3,7}, enumerado na ordem 2,3,7.

A. Calcule V(w), L e N(w).

B. Calcule bin(N(w)) e ℓ(N(w)).

C. Fatore N(w), determine o suporte e verifique se ele está contido em P.

D. Extraia a lista de expoentes e aplique bin e bar a cada um.

E. Escreva a fita sem separadores e seu comprimento.

F. Decodifique a fita, mostrando o resto após cada leitura.

G. Reconstrua o número e retire a sentinela.

H. Calcule B_P(L) e explique o que pode afirmar sobre a complexidade relativa.

I. O que muda se P'={2,3}? É possível aplicar a cota de complexidade com P'?

### Solução, linha a linha

A. V=0·1+1·2+0·4+1·8+0·16=10. L=5. N=32+10=42.

B. bin(42)=[0,1,0,1,0,1]; 32≤42<64, logo ℓ(42)=5.

C. 42=2¹·3¹·7¹, suporte {2,3,7}. Está contido em P.

D. Expoentes [1,1,1]; bin(1)=[1]; cada código bar=[0,1,1]. Todos os códigos têm três bits.

E. Fita 011011011, nove bits.

F. O primeiro decodeBar lê 011 e devolve [1], resto 011011. O segundo lê 011, resto 011. O terceiro lê 011, resto vazio. decodeBin converte cada [1] em 1.

G. 2¹·3¹·7¹=42. bin 42=[0,1,0,1,0,1]; retirar o último 1 recupera w.

H. ℓ(5)=2 e B=3(2·2+3)=21. Como a fita válida tem nove bits, K_D_P(w)≤9≤21. Não se afirma K=9, nem que houve compressão.

I. A lista [1,1] reconstitui 6. A fita não recupera w. O comprimento continua sujeito à cota para a lista de primos, mas não se pode aplicar ecomplexity_le_primeDescriptionBound sem a inclusão do suporte. A falha específica do encoder não é, por si só, uma prova de um valor exato de complexidade.

## 8.3. Exercício integrador 2 — uma compressão real, não apenas uma cota

Fixe P={2} e w como 64 zeros em little-endian.

1. Qual é N(w)?
2. Qual é o único expoente?
3. Quantos bits tem bin do expoente?
4. Qual é o comprimento de bar?
5. Compare com L e com B_P(L).
6. Explique por que a fita é válida.

**Solução:** N(w)=2^64, expoente 64, bin 64 tem 7 bits (seis zeros seguidos de um 1), bar tem 2·7+1=15 bits. B_P(64)=2·6+3=15. O suporte é {2}, portanto o decoder reconstrói N(w) e remove a sentinela, recuperando 64 zeros. A fita de 15 bits é uma descrição válida; K_D_P(w)≤15<64. Essa é uma compressão real relativa ao método fixado. Não é necessário alegar que a descrição de 15 bits é mínima.

Compare com o exemplo de 42 do exercício anterior: uma codificação correta não implica automaticamente compressão.

## 8.4. Exercício integrador 3 — contagem e incompressibilidade

P={2,3}, L=128.

A. Determine k, ℓ(L), B.

B. Determine a cota estrita de cardinalidade e a fração máxima correspondente.

C. Compare com a contagem direta de vetores de expoentes.

D. Mostre que existe uma palavra com fator primo externo.

E. A prova fornece a própria palavra ou um fator concreto?

**Solução:** k=2, ℓ(128)=7, B=2(14+3)=34. A cota estrita é <2^35. Dividir por 2^128 produz fração <2^-93. A contagem direta dos expoentes fornece ≤129²=16641, menor que 2^35. Como B<L, escolhe-se uma palavra incompressível relativa a D_P de comprimento 128: K≥128>34. O teorema do fator externo fornece um primo divisor de N(w) fora de {2,3}. O resultado é existencial, não identifica a palavra ou o primo por um algoritmo.

## 8.5. Reconstrução de provas no Lean: do mais simples ao central

Use um arquivo de estudo separado, por exemplo Estudo.lean. Importe SmoothNumberComplexity e abra os namespaces. Os exemplos abaixo são exercícios pedagógicos; não fazem parte da entrega validada e não foram compilados aqui.

### Nível 1 — tipos e cálculos

~~~lean
import KolmogorovPrimes.SmoothNumberComplexity
open KolmogorovPrimes
open Cslib
open Cslib.Kolmogorov

#eval wordToNat [false, true, false, true, false]
#eval extractExponents [2,3,7] 42
#eval encodeExponents [1,1,1]
#eval decodeExponents 3 (encodeExponents [1,1,1])

example : wordToNat [false, true, false] = 10 := by
  decide

example (w : BinWord) : (bar w).length = 2 * w.length + 1 :=
  length_bar w

example (w : BinWord) : wordToNat w ≠ 0 :=
  wordToNat_ne_zero w
~~~

Preveja o resultado dos quatro #eval antes de executá-los. Os dois últimos examples reutilizam teoremas próprios, em vez de reproduzir suas provas.

### Nível 2 — reconstituir um passo da prova

**Exercício:** a partir da igualdade bin(wordToNat w)=w++[true], demonstre que o comprimento canônico é w.length+1.

Solução pedagógica:

~~~lean
example (w : BinWord) :
    (bin (wordToNat w)).length = w.length + 1 := by
  rw [bin_wordToNat]
  simp
~~~

A primeira linha de prova substitui bin(N(w)) pela concatenação. simp simplifica os comprimentos. Use InfoView para observar a meta antes e depois do rw.

### Nível 3 — recriar a correção de bar

Objetivo: escrever a prova de decodeBar_append sem usar o teorema pronto. A estrutura esperada é:

~~~lean
example (w rest : BinWord) :
    decodeBar (bar w ++ rest) = some (w, rest) := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
    change decodeBar (false :: b :: (bar bs ++ rest)) =
      some (b :: bs, rest)
    simp only [decodeBar, ih]
~~~

Essa é a prova real do projeto, agora como example. Tente obtê-la antes de consultar o código: escreva induction; examine ih e a meta; observe que a fita tem o prefixo de dois bits; faça change e aplique a hipótese.

### Nível 4 — limite de complexidade com as peças prontas

Suponha P finito de primos e suporte contido. Demonstre K≤B, mas não use ecomplexity_le_primeDescriptionBound. Construa h_produces, h_complexity e h_length; compare os tipos das duas últimas provas. O corpo de referência é o teorema do capítulo 6. Escreva cada have e confira no InfoView antes de prosseguir. Seu objetivo é entender por que h_primes e h_support aparecem em pontos distintos.

### Nível 5 — reconstituir a cardinalidade

Sem consultar o corpo, descreva o conjunto C de baixa complexidade. Prove que smoothWords P L está contido em C. Abra a pertinência com change ... at hw; desfaça a conjunção com obtain; aplique a cota de complexidade e reescreva a igualdade de comprimento. Use o limite estrito com +1. Ao final, aplique a monotonicidade de encard e o teorema de contagem. Confira sua reconstrução com encard_smooth_words_lt.

### Nível 6 — reconstruir a prova da infinitude

1. Escreva a assinatura Set.Infinite {p : ℕ | Nat.Prime p}.
2. Introduza a hipótese hfinite e crie P.
3. Construa h_all e h_primes usando as duas equivalências de pertinência.
4. Obtenha L e hL pelo lema de crescimento.
5. Obtenha w, hw e h_incomp.
6. Construa validade e cota superior da complexidade.
7. Obtenha h_short pela cota de comprimento e hL.
8. Obtenha h_long por transitividade e conversão para ℕ.
9. Feche False.

Compare com a prova original do capítulo 5. Depois reconstrua o novo teorema de primo fora de P. Note que o segundo é mais curto por usar resultados intermediários já provados, não porque o raciocínio fundamental tenha desaparecido.

Não é necessário reproduzir integralmente todos os lemas em 15 minutos. É necessário justificar os passos relevantes e explicar de onde vêm as hipóteses.

## 8.6. Banco de perguntas para arguição

Responda em voz alta antes de ler a resposta. As questões de nível avançado exploram limitações e detalhes que podem ser levantados pelos professores.

### Fundamentos

1. **O que é uma palavra binária?** Uma lista finita de bits, inclusive a lista vazia. Não é necessariamente uma representação canônica de um natural.
2. **O que é little-endian?** O primeiro bit tem peso 2⁰, e os pesos crescem ao longo da lista.
3. **Por que a sentinela é necessária?** A avaliação de listas arbitrárias perde zeros redundantes no lado mais significativo. A sentinela preserva a posição final.
4. **Por que N(w)>0?** O bit acrescentado tem peso 2^L, positivo, e os demais termos são não negativos.
5. **Por que log₂ inteiro de N(w) é L?** O valor está entre 2^L e 2^(L+1)−1.
6. **O que é suporte?** Conjunto de índices com expoente não zero na fatoração.
7. **Por que expoentes zero não são descartados?** O decoder associa cada posição da lista a um primo fixo. A ausência de uma posição faria perder o alinhamento.
8. **O que é um número suave?** Um natural positivo cujos fatores primos estão abaixo de um limite; o projeto também admite um conjunto arbitrário P.

### Incompressibilidade

9. **Por que existem 2^L palavras?** Cada uma das L posições admite duas escolhas independentes.
10. **Por que são 2^L−1 fitas menores?** A soma das quantidades 2^j para 0≤j<L é 2^L−1.
11. **Por que uma fita não pode descrever duas palavras?** O método de descrição modela uma computação determinística, com unicidade de saída.
12. **O que é complexidade relativa?** O menor comprimento de uma descrição válida para o método fixado, ou infinito se nenhuma existe.
13. **O que muda numa máquina universal?** Uma máquina universal adequada simula outros métodos com sobrecusto de descrição; a formalização atual não estabelece tal simulação.
14. **Por que P não está na fita?** P é parâmetro fixo do método. O argumento não compara métodos distintos nem escolhe P depois de w.
15. **A incompressibilidade encontra uma palavra concreta?** Não. A versão usada é existencial.
16. **Uma palavra incompressível para D_P é aleatória em sentido universal?** Não. Ela pode simplesmente não ser produzível por D_P.

### Codificação e provas

17. **O que significa Option?** Sucesso com some ou ausência de resultado com none.
18. **Por que o parser retorna sufixo?** Para permitir leitura sucessiva dos códigos concatenados, preservando o restante.
19. **Por que não parar no primeiro bit 1?** Um 1 pode ser um dado. A parada só ocorre na posição de controle.
20. **Qual é o comprimento de bar da palavra vazia?** Um bit, a marca de parada.
21. **Qual é a prova matemática de length_bar?** Base de um bit; cada elemento acrescenta dois; indução estrutural.
22. **Por que decodeExponents conhece k?** A lista de primos faz parte do decoder; ela determina quantos expoentes precisam ser lidos.
23. **O que faz reverse.tail.reverse?** Remove o último elemento da lista, que é a sentinela na saída canônica correta.
24. **Por que não existe uma prova de recuperação para todo P e todo w?** O conjunto pode omitir fatores do número associado.
25. **Por que reconstrução não exige que cada elemento extra de P seja primo?** Se não pertence ao suporte, seu expoente é zero e sua contribuição é 1. A hipótese de primalidade é exigida pela prova de cota tal como implementada.
26. **Como se demonstra e≤L?** p^e divide N(w)>0, logo p^e≤N(w); 2^e≤p^e; aplica-se logaritmo e a identidade da sentinela.

### Extensão

27. **Qual é a principal generalização?** Substituir a hipótese de que P contém todos os primos pela inclusão do suporte de um número particular.
28. **Como obter K≤B?** A fita válida dá K≤|E|; a prova de comprimento dá |E|≤B.
29. **Por que alta complexidade implica fator externo?** Por contrapositiva: se não existisse fator externo, a cota K≤B valeria.
30. **O teorema de contagem usa a prova de infinitude?** Não. Usa a cota de complexidade e a versão quantitativa da incompressibilidade da biblioteca.
31. **Por que usar encard e não card de Finset?** O conjunto é definido por um predicado e a interface de Complexitylib trabalha com cardinalidade estendida de Set.
32. **Por que o +1 no expoente da cota?** Para passar de K≤B ao limiar estrito K<B+1.
33. **É uma cota assintoticamente superior às cotas clássicas?** Não foi demonstrado. A contagem direta de vetores pode ser mais apertada; há cotas aritméticas nas bibliotecas.
34. **A prova de infinitude depende da nova cota quantitativa?** Não na implementação: ela usa a versão existencial do princípio da incompressibilidade e o teorema do fator externo.
35. **Por que L=2^(4k+4)?** É um testemunho explicitamente suficiente, cuja desigualdade é provada por indução. Não precisa ser mínimo.

### Lean, auditoria e contribuição

36. **O que a Mathlib fornece?** Aritmética, fatoração, listas e conjuntos, logaritmos, monotonicidade, tipos e lemas de cardinalidade, entre outros.
37. **O que a Complexitylib fornece?** Descrição, produção, complexidade estendida e os princípios gerais de contagem e incompressibilidade.
38. **O que foi implementado no projeto?** Representações e encodings específicos, correções funcionais, reconstrução local, estimativas de comprimento, método de descrição e aplicações aritméticas.
39. **O que significa um teorema aceito pelo kernel?** O termo de prova possui o tipo da proposição declarada, segundo as regras e axiomas do ambiente.
40. **Por que não minimizar o uso das bibliotecas?** O objetivo é reaproveitar fundamentos corretos e formalizar a conexão nova, não reimplementar resultados disponíveis.
41. **A auditoria garante independência lógica?** Não. Verifica dependências transitivas de uma política explícita de nomes e axiomas.
42. **O que os 4.071 jobs significam?** Tarefas de build, não quantidade de teoremas.
43. **O que são os 9.177 nomes?** Declarações alcançáveis pelo alvo final da extensão na revisão auditada, incluindo dependências das bibliotecas.
44. **O trabalho é inédito?** A contribuição reivindicada é uma integração formal verificada. Não foi realizada uma busca exaustiva que permita afirmar pioneirismo.
45. **Qual é a principal limitação científica?** A complexidade é relativa a um método especializado, a cota de contagem é conservadora e os resultados não constituem uma nova distribuição assintótica de primos.
46. **Como a prova poderia evoluir?** Comparar formalmente a contagem direta de expoentes, verificar códigos mais compactos e estudar a transferência a métodos universais ou outras aplicações quantitativas.
47. **O que acontece se uma prova usar sorry?** Ela pode elaborar recorrendo a sorryAx; a auditoria rejeita esse axioma.
48. **Por que não adicionar module para eliminar os avisos?** A auditoria utiliza a disponibilidade dos corpos das declarações importadas na configuração atual. Mudar o sistema de módulos exige uma revalidação.

## 8.7. Roteiro de apresentação: 14 minutos de conteúdo, 1 de margem

A versão dos slides deve ser conferida separadamente. O roteiro abaixo é uma proposta didática compatível com os resultados, não uma descrição de slides que já estejam atualizados.

| Tempo | Assunto | Mensagem a transmitir |
|---|---|---|
| 0:00–1:00 | Objetivo | Integrar fatoração e complexidade relativa, não reprovar Euclides por novidade matemática |
| 1:00–2:40 | Incompressibilidade | 8 palavras de 3 bits versus 7 descrições menores |
| 2:40–4:00 | Sentinela e suporte | N(w) preserva todos os bits; suporte local basta |
| 4:00–6:10 | Exemplo de 40 | Mostrar o fluxo palavra → número → expoentes → fita → palavra |
| 6:10–8:10 | Cota | e≤L e 2ℓ(L)+3 por expoente; somar k |
| 8:10–10:00 | Resultados da extensão | K≤B, contrapositiva, cardinalidade |
| 10:00–11:40 | Infinitude | Escolher L; aplicar incompressibilidade; primo externo |
| 11:40–13:00 | Lean e auditoria | Módulos e um trecho central, controle e resultados reais |
| 13:00–14:00 | Contribuição e limites | Conexão formal, não nova cota ótima nem complexidade universal |
| 14:00–15:00 | Margem | Transições e eventuais interrupções |

### Como contar a história

Em vez de começar com uma sequência de nomes de teoremas, comece pelo contraste entre objetos e descrições. Depois mostre como a fatoração pode construir descrições de certos objetos. A sentinela e bar aparecem como soluções para problemas concretos de recuperação. Só após o público entender o fluxo apresente a desigualdade e os resultados.

Na arguição, tenha em mente três exemplos: a ambiguidade de [1] e [1,0]; a recuperação de 40 com P={2,3,5}; e a cota para k=2,L=64. Esses três exemplos cobrem a maior parte das motivações.

## 8.8. Estudo ativo e prioridades

Faça uma primeira leitura de todos os capítulos, mas não confunda leitura com domínio. A habilidade necessária é produzir uma explicação sem consultar o material.

**Passagem 1 — fundamentos:** capítulos 1 e 2. Pare sempre que não conseguir calcular um exemplo. Faça os exercícios sem consultar gabaritos.

**Passagem 2 — construção:** capítulos 3, 4 e 5. Execute os #eval no seu ambiente. Em cada prova indutiva, escreva a hipótese de indução e a meta do caso cons.

**Passagem 3 — contribuição:** capítulo 6. Escreva de memória as três relações centrais e demonstre-as em linguagem natural. Depois explique os códigos Lean de ecomplexity_le_primeDescriptionBound e encard_smooth_words_lt.

**Passagem 4 — verificação:** capítulo 7. Saiba distinguir compilação, auditoria e contribuição. Não memorize todas as constantes proibidas, mas explique a lógica do teste.

**Passagem 5 — arguição:** capítulo 8. Faça um ensaio sem consultar o artigo, cronometre e elimine detalhes não essenciais. Responda pelo menos às 15 primeiras perguntas fundamentais e às questões sobre a contribuição.

### Teste de prontidão

- [ ] Explico a finalidade e as limitações do trabalho em uma frase.
- [ ] Calculo V(w), N(w), bin e log2 sem hesitar.
- [ ] Faço a codificação e a decodificação do exemplo de 40.
- [ ] Demonstro a identidade de comprimento de bar.
- [ ] Explico o papel da hipótese de indução em decodeBar_append.
- [ ] Derivo e≤L e B_P(L) no papel.
- [ ] Diferencio fita construída de descrição válida.
- [ ] Explico a generalização da inclusão do suporte.
- [ ] Demonstro K≤B e sua contrapositiva.
- [ ] Demonstro o limite de cardinalidade e o +1.
- [ ] Derivo a infinitude sem usar a prova de Euclides.
- [ ] Explico os axiomas e as limitações da auditoria.
- [ ] Respondo às perguntas sobre originalidade sem exagerar.
- [ ] Termino uma exposição completa em até 14 minutos.

Se uma caixa ainda não estiver marcada, volte ao capítulo correspondente. É mais produtivo descobrir uma lacuna durante o estudo do que tentar esconder uma dificuldade na arguição.
