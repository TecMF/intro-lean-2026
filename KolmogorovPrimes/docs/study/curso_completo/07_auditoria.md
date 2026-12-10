# 7. DependencyAudit.lean — como verificar o caminho da demonstração

[Voltar ao índice](README.md) · [Anterior](06_smooth_number_complexity.md) · [Próximo](08_preparacao_e_arguicao.md)

Fonte: [DependencyAudit.lean](https://github.com/gabrielrmachado/intro-lean-2026/blob/6b4fa373965134fe79ddb8159e546ea165d13f51/KolmogorovPrimes/KolmogorovPrimes/DependencyAudit.lean).

## 7.1. Por que a auditoria é necessária?

Imagine que um professor peça uma demonstração alternativa da infinitude dos primos. É possível declarar o teorema com o mesmo tipo e simplesmente usar um resultado pronto da Mathlib. O kernel do Lean aceitaria a prova, pois ela é correta. Porém isso não atenderia ao objetivo de formalizar o método da incompressibilidade.

A auditoria responde a outra pergunta: **quais declarações e axiomas aparecem direta ou indiretamente na prova aceita?** Ela não é necessária para estabelecer a verdade matemática do teorema. É uma verificação adicional de conformidade com o método pretendido.

Distinga três níveis:

| Nível | Pergunta |
|---|---|
| Demonstração matemática | A conclusão decorre das hipóteses? |
| Kernel Lean | O termo apresentado é uma prova do tipo exigido? |
| Auditoria | A prova utiliza as dependências previstas e evita as proibidas pela política? |

Um arquivo com o nome de um teorema de Mathlib importado não significa que a prova depende desse teorema. Uma importação disponibiliza declarações. A auditoria percorre as declarações efetivamente referenciadas no termo, tipos e estruturas associadas. Por outro lado, buscar apenas texto por um nome proibido não basta, porque um lema auxiliar pode utilizá-lo indiretamente.

## 7.2. Axiomas e lista de nomes proibidos


~~~lean
private def allowedAxioms : List Name :=
  [`propext, `Classical.choice, `Quot.sound]
~~~

A lista permite três axiomas clássicos: propext, Classical.choice e Quot.sound. De forma simplificada:

- propext: proposições logicamente equivalentes podem ser identificadas.
- Classical.choice: permite escolher um elemento de um tipo não vazio, sem fornecer necessariamente um algoritmo de escolha.
- Quot.sound: identifica no quociente representantes relacionados pela relação pertinente.

O uso desses axiomas é comum na biblioteca e no raciocínio clássico. Não é correto dizer que a prova é livre de axiomas. Também não é correto atribuir a ocorrência de um axioma a uma linha específica sem examinar seu caminho transitivo.

sorryAx é um axioma associado a provas omitidas com sorry; não está permitido. A auditoria rejeita axiomas fora da lista.


~~~lean
private def forbidden : List Name :=
  [`Nat.exists_infinite_primes,
   `Nat.not_bddAbove_setOfPred_prime,
   `Nat.infinite_setOfPred_prime,
   `Nat.Primes.infinite,
   `Nat.not_bddAbove_setOf_prime,
   `Nat.infinite_setOf_prime]
~~~

Esses seis nomes identificam resultados de infinitude da Mathlib e aliases conhecidos. A política é finita. Uma prova pode ser correta e ainda assim não atender ao objetivo metodológico se recorrer a algum desses nomes. A inspeção não prova que nenhuma proposição logicamente equivalente à infinitude poderia aparecer no grafo. O controle positivo demonstra que pelo menos uma dependência conhecida é detectada.

## 7.3. Grafo de dependências

Pense em um grafo orientado. Cada nó é uma declaração do ambiente do Lean; há uma aresta de A para B se A referencia B. Exemplo ilustrativo:

    T (teorema final)
      ├─ R (reconstrução)
      │    └─ F (fatoração)
      └─ C (incompressibilidade)
           └─ G (contagem)

T depende transitivamente de F e G. Se A também referencia B e B referencia A por alguma estrutura de tipos e recursão, uma travessia ingênua pode entrar em ciclo. Um conjunto de nomes já visitados evita visitas repetidas.

O ambiente do Lean contém ConstantInfo para declarações. A auditoria coleta as referências da expressão que representa o tipo e, quando disponível, da expressão que representa seu valor ou corpo. A expressão é a representação interna elaborada, não uma linha de texto do arquivo .lean.

### directDependencies


~~~lean
private def directDependencies (info : ConstantInfo) : List Name :=
  let typeDeps := info.type.getUsedConstants.toList
  let valueDeps :=
    match info.value? (allowOpaque := true) with
    | some value => value.getUsedConstants.toList
    | none => []
  let extraDeps :=
    match info with
    | .inductInfo val => val.all ++ val.ctors
    | .recInfo val =>
      val.all ++ val.rules.flatMap (fun rule =>
        rule.ctor :: rule.rhs.getUsedConstants.toList)
    | _ => []
  typeDeps ++ valueDeps ++ extraDeps
~~~

Leitura do código:
1. info.type.getUsedConstants.toList obtém nomes usados no tipo.
2. info.value? (allowOpaque := true) tenta obter o corpo da declaração, inclusive corpos opacos disponíveis. Se some value, coleta nomes do corpo; se none, a lista é vazia.
3. match info trata categorias específicas. Indutivos referenciam os indutivos associados e os construtores. Recursor também referencia regras de redução, com construtor e lado direito da regra.
4. As listas são concatenadas: tipos ++ corpos ++ dependências extras.

O parâmetro allowOpaque é importante porque uma prova de teorema pode estar encapsulada como declaração opaca. A auditoria quer olhar além de sua assinatura. O módulo evita deliberadamente o cabeçalho module para permitir a inspeção dos corpos importados no ambiente usado. Isso explica os avisos do Lean sobre importação de módulos: são avisos já conhecidos, não erros de demonstração. Não altere esse comportamento sem revalidar a auditoria.

## 7.4. Travessia recursiva


~~~lean
private partial def collectDependencies
    (env : Lean.Kernel.Environment)
    (todo : List Name)
    (seen : Std.HashSet Name) : Except String (Std.HashSet Name) := do
  match todo with
  | [] => return seen
  | name :: rest =>
    if seen.contains name then
      collectDependencies env rest seen
    else
      match env.find? name with
      | none => throw s!"Cannot inspect declaration: {name}"
      | some info =>
        if let .axiomInfo _ := info then
          unless allowedAxioms.contains name do
            throw s!"Unexpected axiom or unavailable proof body: {name}"
        collectDependencies env
          (directDependencies info ++ rest) (seen.insert name)
~~~

Tipos:
- env: ambiente do kernel consultado;
- todo: lista de nomes pendentes;
- seen: conjunto hash dos nomes já visitados;
- Except String (Std.HashSet Name): resultado de erro com mensagem ou sucesso contendo o conjunto de nomes.

A função recebe uma lista pendente, portanto a estratégia pode ser explicada como uma busca no grafo.

1. Se todo está vazio, return seen encerra a busca com sucesso.
2. Se há name::rest, verifica se name já está em seen.
3. Se já foi visitado, ignora name e continua com rest.
4. Caso contrário, env.find? name consulta sua declaração. none é erro; some info fornece a informação.
5. Se info é axiomInfo, verifica se name pertence à lista permitida. Se não pertencer, throw interrompe a busca.
6. Chama recursivamente collectDependencies com directDependencies info ++ rest e seen.insert name.

O uso de partial def permite definir uma função recursiva sem provar terminação estrutural ao Lean. Aqui a lista pendente pode aumentar, mesmo que o ambiente seja finito. O conjunto seen evita ciclos e, conceitualmente, garante que cada declaração seja expandida no máximo uma vez. O projeto não contém um teorema formal de terminação ou correção dessa travessia. É metaprogramação executada durante a elaboração, separada das provas matemáticas.

Exemplo manual: se todo=[T], seen=∅, visita T e acrescenta R,C. Depois visita R, acrescenta F. Visita F e segue para C, que acrescenta G. Ao final seen={T,R,F,C,G}. Se G também referencia F, F será pulado por já estar em seen.

## 7.5. A auditoria original


~~~lean
-- Informational report produced by Lean itself.
#print axioms KolmogorovPrimes.infinite_primes_by_incompressibility

-- Execute the audit at elaboration time; a failed condition is a build error.
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let kernelEnv := env.toKernelEnv
  let target := `KolmogorovPrimes.infinite_primes_by_incompressibility
  let control := `Nat.infinite_setOfPred_prime

  -- Control: the Mathlib proof must lead to Euclid's infinitude theorem.
  let controlDeps ←
    match collectDependencies kernelEnv [control] {} with
    | .ok deps => pure deps
    | .error msg => throwError "Control audit failed: {msg}"
  unless controlDeps.contains `Nat.exists_infinite_primes do
    throwError "Control audit failed: Euclid's theorem was not detected."
  logInfo "Control passed: the existing Mathlib proof was detected."

  -- Check the actual proof and all its reachable declarations.
  let deps ←
    match collectDependencies kernelEnv [target] {} with
    | .ok result => pure result
    | .error msg => throwError "Dependency audit failed: {msg}"
  for name in forbidden do
    if deps.contains name then
      throwError "Forbidden dependency in {target}: {name}"

  -- Positive checks: the intended mathematical ingredients must occur in the closure.
  let required : List Name :=
    [`Nat.prod_factorization_pow_eq_self,
     `Cslib.Kolmogorov.DescriptionMethod.exists_length_eq_le_ecomplexity,
     `Cslib.Kolmogorov.DescriptionMethod.ecomplexity_le_length]
  for name in required do
    unless deps.contains name do
      throwError "Expected dependency not found: {name}"

  -- Independent check with Lean's own transitive axiom collector.
  let axioms ← Lean.collectAxioms target
  for name in axioms do
    unless allowedAxioms.contains name do
      throwError "Unexpected axiom in {target}: {name}"

  logInfo m!"Dependency audit passed: {deps.size} declarations inspected."
  logInfo "No listed Mathlib infinitude theorem occurs in the dependency closure."
  logInfo "The intended factorization and incompressibility results were detected."
  logInfo m!"Axioms reported by Lean: {axioms.toList}"
~~~

O primeiro #print axioms é um comando próprio do Lean que exibe axiomas transitivos. set_option maxHeartbeats 0 in remove o limite de heartbeats do comando seguinte, permitindo a inspeção de milhares de declarações; não muda as hipóteses do teorema.

run_cmd do executa uma ação durante a elaboração. getEnv fornece o ambiente; .toKernelEnv fornece a representação utilizada pela travessia. Os acentos graves antes dos nomes criam valores Name, não chamam teoremas.

### Controle positivo

O alvo de controle é Nat.infinite_setOfPred_prime, a declaração conhecida da Mathlib. A travessia deve encontrar Nat.exists_infinite_primes. Se não encontrar, throwError interrompe a auditoria. Esse teste é importante porque evita confiar cegamente numa travessia que, por algum motivo, deixasse de seguir corpos de prova.

### Alvo principal

A segunda travessia parte de infinite_primes_by_incompressibility. O comando:
- rejeita qualquer erro retornado pelo coletor;
- verifica a ausência de cada nome da lista forbidden;
- verifica a presença de três resultados exigidos: identidade de fatoração, existência de palavra incompressível e cota de complexidade de uma descrição válida;
- executa Lean.collectAxioms target e confere a lista permitida novamente;
- registra as mensagens de sucesso.

A presença de um resultado no grafo não é uma prova sobre seu papel semântico em cada subprova. O relatório combina a inspeção da prova explícita com a política de dependências.

## 7.6. Auditoria dos oito novos teoremas


~~~lean
#print axioms KolmogorovPrimes.encard_smooth_words_lt
#print axioms KolmogorovPrimes.exists_prime_outside_finset_by_incompressibility

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let kernelEnv := env.toKernelEnv

  let factorization := `Nat.prod_factorization_pow_eq_self
  let upperBound :=
    `Cslib.Kolmogorov.DescriptionMethod.ecomplexity_le_length
  let counting :=
    `Cslib.Kolmogorov.DescriptionMethod.encard_setOf_ecomplexity_lt
  let existence :=
    `Cslib.Kolmogorov.DescriptionMethod.exists_length_eq_le_ecomplexity

  let targets : List (Name × List Name) :=
    [(`KolmogorovPrimes.reconstruct_extract_eq_self_of_support_subset,
        [factorization]),
     (`KolmogorovPrimes.decodePrimeWord_encode_of_support_subset,
        [factorization, `KolmogorovPrimes.decodeExponents_encode,
         `KolmogorovPrimes.bin_wordToNat]),
     (`KolmogorovPrimes.primeDescriptionMethod_produces_of_support_subset,
        [factorization, `KolmogorovPrimes.decodePrimeWord_encode_of_support_subset]),
     (`KolmogorovPrimes.ecomplexity_le_primeDescriptionBound,
        [factorization, upperBound, `KolmogorovPrimes.primeEncode_length]),
     (`KolmogorovPrimes.exists_prime_factor_outside_of_high_complexity,
        [factorization, upperBound,
         `KolmogorovPrimes.ecomplexity_le_primeDescriptionBound]),
     (`KolmogorovPrimes.encard_smooth_words_lt,
        [factorization, upperBound, counting,
         `KolmogorovPrimes.ecomplexity_le_primeDescriptionBound]),
     (`KolmogorovPrimes.exists_word_with_prime_factor_outside,
        [factorization, upperBound, existence,
         `KolmogorovPrimes.exists_prime_factor_outside_of_high_complexity]),
     (`KolmogorovPrimes.exists_prime_outside_finset_by_incompressibility,
        [factorization, upperBound, existence,
         `KolmogorovPrimes.exists_word_with_prime_factor_outside,
         `KolmogorovPrimes.exists_compression_length])]

  let extensionForbidden :=
    `KolmogorovPrimes.infinite_primes_by_incompressibility :: forbidden

  for (target, required) in targets do
    let deps ←
      match collectDependencies kernelEnv [target] {} with
      | .ok result => pure result
      | .error msg => throwError "Extension audit failed for {target}: {msg}"
    for name in extensionForbidden do
      if deps.contains name then
        throwError "Forbidden dependency in {target}: {name}"
    for name in required do
      unless deps.contains name do
        throwError "Expected dependency not found in {target}: {name}"
    let axioms ← Lean.collectAxioms target
    for name in axioms do
      unless allowedAxioms.contains name do
        throwError "Unexpected axiom in {target}: {name}"
    logInfo m!"Extension audit passed: {target}; {deps.size} declarations inspected."
    logInfo m!"Axioms reported by Lean: {axioms.toList}"

  logInfo "Restricted-prime-support extension: all eight dependency audits passed."
~~~

Há uma segunda execução de run_cmd. Observe que o código não usa uma única lista de dependências positivas para todos os teoremas. A reconstrução aritmética não precisa usar o princípio de incompressibilidade, por exemplo. Cada alvo recebe sua própria lista de dependências esperadas.

| Alvo | Ingredientes positivos que precisam aparecer |
|---|---|
| Reconstrução generalizada | Produto da fatoração |
| Decodificação generalizada | Fatoração, correção da lista de expoentes, sentinela |
| Produção generalizada | Fatoração e decodificação generalizada |
| Cota de complexidade | Fatoração, cota de descrição válida, comprimento do encoder |
| Fator externo | Fatoração, cota de descrição válida, cota de complexidade |
| Cardinalidade | Fatoração, cota de descrição válida, contagem de baixa complexidade, cota de complexidade |
| Palavra com fator externo | Fatoração, cota de descrição válida, existência de palavra incompressível, fator externo |
| Primo fora de P | Fatoração, cota de descrição válida, existência de palavra incompressível, palavra com fator externo, comprimento suficiente |

extensionForbidden acrescenta o teorema de infinitude original à lista de proibições. Isso evita que a extensão obtenha suas conclusões simplesmente reutilizando nossa prova anterior.

O loop for (target, required) in targets percorre pares de nome do alvo e lista de requisitos. Para cada um, executa a busca, verifica proibições e dependências positivas, e confere axiomas com Lean.collectAxioms. Se alguma condição falhar, throwError interrompe a elaboração. As mensagens finais informam cada resultado aprovado e a aprovação conjunta.

## 7.7. Interpretação dos resultados reais

O autor reportou os seguintes resultados após executar lake env lean KolmogorovPrimes/DependencyAudit.lean e lake build no ambiente fixado:

| Teorema | Declarações transitivas inspecionadas |
|---|---:|
| Infinitude original | 9.170 |
| Reconstrução generalizada | 5.378 |
| Decodificação generalizada | 5.510 |
| Produção generalizada | 5.543 |
| Limite de complexidade relativa | 6.945 |
| Fator externo | 6.960 |
| Cardinalidade | 9.113 |
| Palavra com fator externo | 9.134 |
| Primo fora de P | 9.177 |

Todas as nove auditorias passaram. Axiomas reportados em todos os alvos: propext, Classical.choice, Quot.sound. Nenhum nome proibido foi detectado; todos os resultados exigidos foram encontrados; nenhum axioma fora da lista foi reportado.

O build do novo módulo concluiu 2.713 jobs; o build integral concluiu 4.071 jobs. Jobs são unidades de trabalho do Lake, não teoremas. As contagens das declarações por teorema se sobrepõem, porque vários alvos usam os mesmos lemas e tipos. Não as some para alegar quantidade de resultados próprios.

O registro da revisão matemática validada é 853d1bc53d373493be8f718308581abdd25c0470; os corpos das provas estudados neste guia correspondem à revisão indicada no índice. A compilação foi executada pelo autor, não pelo ambiente que elaborou este guia.

## 7.8. Exercícios

1. Uma prova de T usa A, e A usa o lema proibido B. Uma busca textual em T basta?
2. Explique por que o grafo pode conter referências vindas dos tipos, não só dos corpos.
3. O que acontece se uma declaração pendente não for encontrada no ambiente?
4. Por que seen é um conjunto de nomes?
5. O que o controle positivo verifica?
6. Por que a reconstrução não exige a contagem da Complexitylib na auditoria?
7. Qual a diferença entre um axioma permitido e um axioma inesperado?
8. É possível afirmar que a auditoria demonstra independência lógica de toda proposição equivalente à infinitude?
9. A contagem 9.177 representa quantos teoremas foram escritos pelo autor?
10. Por que o teorema final da extensão não deve depender do teorema original?

Gabarito: 1. Não, é preciso seguir A→B. 2. Tipos são expressões com referências a constantes. 3. A busca retorna erro e o comando falha. 4. Permite testar visitas e evitar repetições. 5. Que uma dependência conhecida da prova clássica é encontrada. 6. É um lema aritmético e sua política exige o ingrediente de fatoração. 7. A lista permite os três axiomas clássicos; outros causam falha. 8. Não, a política de nomes é finita. 9. Nenhuma interpretação direta: conta declarações transitivas, incluindo bibliotecas e tipos. 10. Para evidenciar que a extensão deriva a existência por sua própria cadeia de incompressibilidade.

**Checkpoint oral:** explique em 60 segundos o propósito da auditoria, o controle positivo, a lista proibida, a lista positiva e os três axiomas. Termine com a limitação metodológica.
