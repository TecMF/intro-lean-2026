# Guia completo de estudo — Fatoração, complexidade relativa e Lean 4

**INF2290 — PUC-Rio | KolmogorovPrimes**

Este guia é uma segunda versão, substancialmente ampliada, do material didático do projeto. Foi concebido para permitir a leitura por alguém que domina a matemática escolar, mas ainda não tem familiaridade com complexidade de Kolmogorov ou assistentes de prova. Não exige a leitura prévia do artigo. O objetivo final é compreender a matemática e ser capaz de reconstruir as demonstrações em Lean, em vez de decorar as listagens.

A revisão dos códigos utilizada é [6b4fa37](https://github.com/gabrielrmachado/intro-lean-2026/tree/6b4fa373965134fe79ddb8159e546ea165d13f51/KolmogorovPrimes/KolmogorovPrimes), na branch develop no momento da elaboração. Os trechos das declarações matemáticas reproduzem o código dessa revisão; as explicações, exemplos adicionais, exercícios, analogias e roteiro são material pedagógico. A biblioteca CSLib Frontier (Complexitylib) foi consultada na revisão fc70c51eddf647ccd145be50dde5c192c6e8bb12. Os resultados de compilação e auditoria correspondem às saídas fornecidas pelo autor para a versão matemática validada. Os exemplos adicionais não foram executados neste ambiente; devem ser testados em arquivo de estudo separado.

## Como utilizar

A ordem abaixo é cumulativa. Cada capítulo apresenta conceitos, explicações do código, exemplos, perguntas e respostas. Leia um capítulo, responda às perguntas sem consultar o gabarito e então tente explicar a ideia em voz alta.

| Capítulo | Conteúdo | Objetivo |
|---|---|---|
| [1. Fundamentos matemáticos](01_fundamentos_matematicos.md) | Naturais, potências, logaritmos, fatoração, conjuntos, bits, contagem e complexidade | Entender os formalismos do zero |
| [2. Lean e lógica](02_lean_e_logica.md) | Tipos, funções, recursão, proposições, táticas, indução e coerções | Aprender a ler e reconstruir provas |
| [3. Basic.lean](03_basic.md) | 12 declarações, representação, sentinela, logaritmo e incompressibilidade | Entender a passagem palavra ↔ natural |
| [4. SelfTerminatingCode.lean](04_self_terminating.md) | 4 declarações, código bar, parsing, sufixo e prova por indução | Entender como uma fita é decodificada |
| [5. InfinitudePrimes.lean](05_infinitude.md) | 22 declarações, fatoração, expoentes, codificação, crescimento e teorema original | Reconstruir toda a prova da infinitude |
| [6. SmoothNumberComplexity.lean](06_smooth_number_complexity.md) | 10 declarações, oito teoremas novos e interfaces da Complexitylib | Dominar a contribuição estendida |
| [7. DependencyAudit.lean](07_auditoria.md) | Travessia, controle, axiomas, política e resultados | Explicar a verificação metodológica |
| [8. Preparação e arguição](08_preparacao_e_arguicao.md) | Exercícios integradores, laboratórios Lean, 48 perguntas e roteiro de 15 minutos | Ganhar autonomia para defender o trabalho |

A leitura cobre as **48 declarações matemáticas** dos quatro módulos, incluindo definições, teoremas públicos e lemas privados, além do código da auditoria e de trechos essenciais da biblioteca. O antigo [GUIA_ESTUDO.md](../GUIA_ESTUDO.md) permanece disponível como revisão rápida; este material o complementa, sem substituí-lo no histórico.

## Mapa do raciocínio

    Palavra w → N(w) positivo → expoentes da fatoração
          → códigos autodelimitados → descrição E_P(w)
          → decoder D_P → recuperação sob suporte restrito
          → K_D_P(w) ≤ B_P(L)
                ├─ contagem de palavras suaves
                └─ alta complexidade implica fator primo externo
                       ↓
                  existência de palavra incompressível
                  para um comprimento suficientemente grande
                       ↓
                  primo fora de qualquer conjunto finito

O projeto preserva também a demonstração direta original. Não existe dependência da nova cota quantitativa para a prova de infinitude na implementação: são aplicações paralelas da mesma construção.

## Notação de referência rápida

- P: conjunto finito de primos; k=|P|.
- L=|w|: comprimento da palavra.
- N(w): número positivo associado pela sentinela.
- S_n: suporte da fatoração do número n.
- ℓ(n): logaritmo inteiro de base 2, com ℓ(0)=0.
- E_P(w): fita construída pelo encoder.
- D_P: método de descrição fixado pela enumeração de P.
- K_D_P(w): complexidade estendida relativa a D_P.
- B_P(L)=k(2ℓ(L)+3): cota uniforme.
- S_{P,L}: palavras de comprimento L cujos números associados têm suporte contido em P.

## O que deve ser defendido

A construção integra resultados aritméticos da Mathlib com a teoria de descrição da Complexitylib. A contribuição é a verificação formal dessa conexão e das consequências derivadas. Não se afirma uma descoberta matemática inédita, uma cota de números suaves ótima ou uma prova nova do Teorema dos Números Primos. O método de descrição é especializado, não universal.

**Comece pelo [capítulo 1](01_fundamentos_matematicos.md).** Se já dominar o básico, teste-se com os exercícios e avance apenas quando conseguir explicar as respostas.
