# Three-page crossing numbers of complete bipartite graphs

[![Lean proofs](https://github.com/philipphungerlaender-coder/three-page-crossing-numbers/actions/workflows/verify.yml/badge.svg)](https://github.com/philipphungerlaender-coder/three-page-crossing-numbers/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25609297.svg)](https://doi.org/10.5281/zenodo.25609297)

**Status: proved.** Every bound in the table below has a complete proof in Lean 4. The proofs use only the three standard axioms of Lean, and `lake comparator` confirms that they show exactly the statements in [`Challenge.lean`](Challenge.lean).

The 3-page crossing number ν₃(G) is the least number of crossings in a drawing of G with all vertices on a line and every edge in one of three half-planes bounded by this line (a book drawing with three pages).

**K_{6,n}:** ν₃(K_{6,n}) = 3⌊(n − 1)(n − 2)/6⌋ for all n ≥ 303, and ½n(n − 3) − 2 ≤ ν₃(K_{6,n}) ≤ 3⌊(n − 1)(n − 2)/6⌋ for all n.

**K_{9,n}:** ν₃(K_{9,n}) = 9⌊(n − 1)(n − 2)/6⌋ for all n ≥ 1203 divisible by 3, and 3/2 · n(n − 3) − 9 ≤ ν₃(K_{9,n}) ≤ 9⌊(n − 1)(n − 2)/6⌋ for all n.

| Graph | Proved for all n | Asymptotic constant lim ν₃/n² |
|---|---|---|
| K_{5,n} | 71n² − 1140n ≤ 228 ν₃ ≤ 71(n + 113)² | **71/228**, exact |
| K_{7,n} | 1581n² − 20622n ≤ 1964 ν₃ ≤ 1581(n + 981)² | **1581/1964**, exact |
| K_{8,n} | 7n² − 84n ≤ 6 ν₃ and ν₃ ≤ 7⌊(n − 1)(n − 2)/6⌋ | **7/6**, exact |
| K_{m,n}, m ≥ 9 | 48 ν₃ ≥ m(m − 1)(n² − 3n − 6) | at least m(m − 1)/48 |

For all m and n:

> 0.0275 m²n² − mn(m + n)/4 ≤ ν₃(K_{m,n}) ≤ ⌊(m − 1)(m − 2)/6⌋ ⌊(n − 1)(n − 2)/6⌋

If m, n ≥ 100, the lower bound holds with mn(m + n)/12 instead of mn(m + n)/4:

> 0.0275 m²n² − mn(m + n)/12 ≤ ν₃(K_{m,n})

So for large m and n, the constant lim ν₃(K_{m,n})/(m²n²) lies between **0.0275** and **1/36 ≈ 0.0278**, and the term mn(m + n)/12 is the same as in the upper bound.

The upper bounds with ⌊·⌋ are the general construction of de Klerk, Pasechnik and Salazar ([arXiv:1210.2918](https://arxiv.org/abs/1210.2918)). So this construction is optimal for m = 6 and n ≥ 303 and for m = 9 and n ≥ 1203 divisible by 3. It is asymptotically optimal for m = 8, but not for m = 5 and m = 7, where it gives 1/3 and 5/6. For large m and n the optimum is at least 99 percent of its value.

Not part of the formal proof: a computer enumeration shows that the construction is optimal for m = 6 exactly if n ≤ 3, n = 12, n = 15 or n ≥ 18, and gives the values for all other n (Section 9 of the paper, programs in [`enumeration/`](enumeration/README.md)).

The paper is in [`paper/`](paper/three-page-crossing-numbers.pdf). The results were first published on Zenodo on 24 December 2026. All versions, further certificates and all drawings are there: [10.5281/zenodo.25609297](https://doi.org/10.5281/zenodo.25609297).

## Check it yourself

With [elan](https://github.com/leanprover/elan) installed:

```
git clone https://github.com/philipphungerlaender-coder/three-page-crossing-numbers
cd three-page-crossing-numbers
lake comparator
```

`lake comparator` needs Linux and `bubblewrap`. It builds the library, compares the theorems with `Challenge.lean`, checks the axioms and runs the Lean kernel. `lake build` alone works on every system. On two processor cores, `lake build` takes about 22 minutes and `lake comparator` about 45 minutes, with up to 3 GB of memory per process. On a computer with 8 GB of memory, build with at most two processes at a time (`LEAN_NUM_THREADS=2 lake build`). The library does not depend on Mathlib.

To trust the results, it is enough to read `Challenge.lean`: about 35 lines of definitions, followed by the statements.

| Theorem | Statement |
|---|---|
| `K5.crossing_number_K5n`, `K5.limit_K5n` | bounds and limit for K_{5,n} |
| `K6.crossing_number_K6n`, `K6.crossing_number_K6n_large`, `K6.limit_K6n` | bounds for all n, exact value for n ≥ 303 and limit for K_{6,n} |
| `K7.crossing_number_K7n`, `K7.limit_K7n` | bounds and limit for K_{7,n} |
| `K8.crossing_number_K8n`, `K8.limit_K8n` | bounds and limit for K_{8,n} |
| `K9.crossing_number_K9n`, `K9.crossing_number_K9n_large`, `K9.limit_K9n` | bounds for all n, exact value for n ≥ 1203 divisible by 3 and limit for K_{9,n} |
| `K9.lower_bound_general` | lower bound for all m ≥ 9 |
| `crossing_number_Kmn`, `crossing_number_Kmn_large`, `limit_Kmn` | bounds for all m and n, better lower bound for m, n ≥ 100, and the limit m, n → ∞ |

## How the proof works

1. A drawing of K_{m,n} is turned into a list of n types. A type records the gap between the m fixed vertices in which a vertex lies, and the pages of its m edges.
2. For every pair of types the number of forced crossings is compared with a sum of squares of integer functions. The functions were found by semidefinite programming. The Lean kernel evaluates the inequality for all pairs of types.
3. For m = 5 and m = 7 the types in a list with the fewest forced crossings satisfy additional local conditions. A case distinction then gives the exact constant. For m = 8 the inequality is multiplied by weights of the pairs, and a condition of second order for these lists gives the exact constant.
4. For m = 6 and m = 9 the inequality in step 2 is sharp enough to show that the types of a drawing with few crossings lie close to one of two optimal types if n is large. A second, small certificate for the types close to them gives the exact value.
5. The upper bounds come from explicit drawings: periodic ones with period 114 for m = 5 and 982 for m = 7, and the construction of de Klerk, Pasechnik and Salazar otherwise.
6. The lower bound for all m and n is a flag algebra proof. For fixed vertices of a drawing, squares of sums over all further vertices are combined such that the inequality holds for every drawing of K_{3,4}. The kernel checks all 5 · 3¹² such drawings. The error terms disappear when every vertex is replaced by many copies.

`BookCrossing/Num` and `BookCrossing/Check` contain the general part, `BookCrossing/K5` to `K9` the certificates and main theorems for fixed m, `BookCrossing/Cyclic` the evaluation for m = 6 and m = 9, `BookCrossing/Weighted` the evaluation for m = 8, and `BookCrossing/Flag` the proof for all m and n. The programs that produced the certificates are in [`certificates/`](certificates/README.md). They are not needed for checking. `certificates/m6_m9/pruefe_exakt.py` (K_{6,n} and K_{9,n}), `certificates/m7/pruefe_k7.py` (K_{7,n}), `certificates/m8/pruefe_k8.py` (K_{8,n}) and `certificates/mn/pruefe_mn.py` (all m and n) check the certificates a second time without Lean.

## Open

- The constants for m ≥ 10, and the exact value for m = 9 if n is not divisible by 3 (known up to 2 for n ≥ 1203).
- Is 1/36 the exact constant for large m and n?

## Citation

> P. Hungerländer, *Three-page crossing numbers of complete bipartite graphs*, Zenodo, 2026, https://doi.org/10.5281/zenodo.25609297

## Use of AI

This work is the result of a cooperation between the author and a large language model, Claude (Anthropic), with Claude Opus 5.6 at the effort level Max as the main model. The author chose the research direction and decided on the steps of the work. The model was used substantially in all parts, that is, for the mathematical arguments, the programs and certificates, the formal proofs, the literature search and the text. See the section "Tool and computational resource disclosure" of the paper.

## License

Lean files and programs: Apache License 2.0. Paper: CC BY 4.0.
