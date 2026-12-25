# Three-page crossing numbers of complete bipartite graphs

[![Lean proofs](https://github.com/philipphungerlaender-coder/three-page-crossing-numbers/actions/workflows/verify.yml/badge.svg)](https://github.com/philipphungerlaender-coder/three-page-crossing-numbers/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25609297.svg)](https://doi.org/10.5281/zenodo.25609297)

**Status: proved.** Every bound in the table below has a complete proof in Lean 4. The proofs use only the three standard axioms of Lean, and `lake comparator` confirms that they show exactly the statements in [`Challenge.lean`](Challenge.lean).

The 3-page crossing number ν₃(G) is the least number of crossings in a drawing of G with all vertices on a line and every edge in one of three half-planes bounded by this line (a book drawing with three pages).

| Graph | Proved for all n | Asymptotic constant lim ν₃/n² |
|---|---|---|
| K_{5,n} | 71n² − 1140n ≤ 228 ν₃ ≤ 71(n + 113)² | **71/228**, exact |
| K_{6,n} | n² − 15n ≤ 2 ν₃ ≤ n² | **1/2**, exact |
| K_{7,n} | 1581n² − 20622n ≤ 1964 ν₃ ≤ 1581(n + 981)² | **1581/1964**, exact |
| K_{m,n}, m ≥ 7 | 82488 ν₃ ≥ m(m − 1)(1581n² − 20622n) | at least m(m − 1) · 527/27496 |

For all m and n:

> 0.0267 m²n² − mn(m + n)/4 ≤ ν₃(K_{m,n}) ≤ m(m − 1) n(n − 1)/36

So for large m and n, the constant lim ν₃(K_{m,n})/(m²n²) lies between **0.0267** and **1/36 ≈ 0.0278**.

The general construction of de Klerk, Pasechnik and Salazar ([arXiv:1210.2918](https://arxiv.org/abs/1210.2918)) gives 1/3, 1/2 and 5/6 for m = 5, 6, 7, and 1/36 for large m and n. So it is asymptotically optimal for m = 6, but not for m = 5 and m = 7, and for large m and n the optimum is at least 96 percent of its value.

The paper is in [`paper/`](paper/three-page-crossing-numbers.pdf). The results were first published on Zenodo on 24 December 2026. All versions, further certificates and all drawings are there: [10.5281/zenodo.25609297](https://doi.org/10.5281/zenodo.25609297).

## Check it yourself

With [elan](https://github.com/leanprover/elan) installed:

```
git clone https://github.com/philipphungerlaender-coder/three-page-crossing-numbers
cd three-page-crossing-numbers
lake comparator
```

`lake comparator` needs Linux and `bubblewrap`. It builds the library, compares the theorems with `Challenge.lean`, checks the axioms and runs the Lean kernel. `lake build` alone works on every system. On two processor cores, `lake build` takes about 4 minutes and `lake comparator` about 12 minutes, with up to 2.4 GB of memory per process. The library does not depend on Mathlib.

To trust the results, it is enough to read `Challenge.lean`: about 35 lines of definitions, followed by the statements.

| Theorem | Statement |
|---|---|
| `K5.crossing_number_K5n`, `K5.limit_K5n` | bounds and limit for K_{5,n} |
| `K6.crossing_number_K6n`, `K6.limit_K6n` | bounds and limit for K_{6,n} |
| `K7.crossing_number_K7n`, `K7.limit_K7n` | bounds and limit for K_{7,n} |
| `lower_bound_general` | lower bound for all m ≥ 7 |
| `crossing_number_Kmn`, `limit_Kmn` | bounds for all m and n, and for the limit m, n → ∞ |

## How the proof works

1. A drawing of K_{m,n} is turned into a list of n types. A type records the gap between the m fixed vertices in which a vertex lies, and the pages of its m edges.
2. For every pair of types the number of forced crossings is compared with a sum of squares of integer functions. The functions were found by semidefinite programming. The Lean kernel evaluates the inequality for all pairs of types.
3. For m = 5 and m = 7 the types in a list with the fewest forced crossings satisfy additional local conditions. A case distinction then gives the exact constant.
4. The upper bounds come from explicit periodic drawings with period 114 for m = 5, 3 for m = 6 and 982 for m = 7.
5. The lower bound for all m and n is a flag algebra proof. For fixed vertices of a drawing, squares of sums over all further vertices are combined such that the inequality holds for every drawing of K_{3,3}. The kernel checks all 4 · 3⁹ such drawings. The error terms disappear when every vertex is replaced by many copies.

`BookCrossing/Num` and `BookCrossing/Check` contain the general part, `BookCrossing/K5`, `K6` and `K7` the certificates and main theorems for fixed m, and `BookCrossing/Flag` the proof for all m and n. The programs that produced the certificates are in [`certificates/`](certificates/README.md). They are not needed for checking. `certificates/m7/pruefe_k7.py` and `certificates/mn/pruefe_mn.py` check the certificates for K_{7,n} and for all m and n a second time without Lean.

## Open

- The constants for m ≥ 8.
- Is 1/36 the exact constant for large m and n?

## Citation

> P. Hungerländer, *Three-page crossing numbers of complete bipartite graphs*, Zenodo, 2026, https://doi.org/10.5281/zenodo.25609297

## Use of AI

This work is the result of a cooperation between the author and a large language model, Claude (Anthropic), with Claude Opus 5.6 at the effort level Max as the main model. The author chose the research direction and decided on the steps of the work. The model was used substantially in all parts, that is, for the mathematical arguments, the programs and certificates, the formal proofs, the literature search and the text. See the section "Tool and computational resource disclosure" of the paper.

## License

Lean files and programs: Apache License 2.0. Paper: CC BY 4.0.
