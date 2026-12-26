# Three-page crossing numbers of complete bipartite graphs

[![Lean proofs](https://github.com/philipphungerlaender-coder/three-page-crossing-numbers/actions/workflows/verify.yml/badge.svg)](https://github.com/philipphungerlaender-coder/three-page-crossing-numbers/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25609297.svg)](https://doi.org/10.5281/zenodo.25609297)

**Status: proved.** Every bound in the table below has a complete proof in Lean 4. The proofs use only the three standard axioms of Lean, and `lake comparator` confirms that they show exactly the statements in [`Challenge.lean`](Challenge.lean).

The 3-page crossing number ν₃(G) is the least number of crossings in a drawing of G with all vertices on a line and every edge in one of three half-planes bounded by this line (a book drawing with three pages).

**All m and n:** De Klerk, Pasechnik and Salazar ([arXiv:1210.2918](https://arxiv.org/abs/1210.2918)) gave a drawing of K_{m,n} with U(m,n) = ⌊(m − 1)(m − 2)/6⌋⌊(n − 1)(n − 2)/6⌋ crossings. It is optimal up to at most (m + n)²/2 crossings:

> U(m,n) − (m + n)²/2 ≤ ν₃(K_{m,n}) ≤ U(m,n) for all m and n.

So ν₃(K_{m,n})/(m²n²) converges to **1/36** for m, n → ∞. A drawing in which every vertex has the same number of edges on each of the three pages has at least U(m,n) crossings.

**For which m and n is the drawing optimal?** There is a number N such that for all m, n ≥ N

> ν₃(K_{m,n}) = U(m,n) if and only if neither m nor n leaves the remainder 1 modulo 3, or exactly one of them leaves the remainder 1 and the other one is divisible by 3 and smaller.

**The exact value for large m ≤ n:** For every ε > 0 there is a number N such that for all n ≥ m ≥ N

> ν₃(K_{m,n}) = U(m,n) − g(m,n),

where for m ≡ 1 (mod 3) we need n ≤ (2 − ε)m, or n ≤ (3 − ε)m if n is divisible by 3. If m does not leave the remainder 1 modulo 3, there is no condition on n/m. Here

| m mod 3 | n mod 3 | g(m,n) |
|---|---|---|
| 1 | 1 | max(⌊n/3⌋, 2⌊n/3⌋ − ⌊m/3⌋ − 1) |
| 1 | 2 | 2⌊n/3⌋ − 1 |
| 1 | 0 | 2⌊n/3⌋ − 2⌊m/3⌋ − 1 |
| 2 | 1 | 2⌊m/3⌋ − 1 |
| all other cases | | 0 |

For all 4 ≤ m ≤ n this is an upper bound. For m ≡ 1 (mod 3) the factors 2 and 3 are best possible: there are better drawings for n ≥ 2m + 5 (n ≡ 1), n ≥ 2m + 6 (n ≡ 2) and n ≥ 3m + 3 (n ≡ 0).

The proofs give no useful value of N.

**K_{6,n}:** ν₃(K_{6,n}) = 3⌊(n − 1)(n − 2)/6⌋ − e(n) with e(n) = 2 for n = 10, 11, e(n) = 1 for n = 4, …, 9, 13, 14, 16, 17, and e(n) = 0 for all other n. So the value is known for every n.

**K_{9,n}:** ν₃(K_{9,n}) = 9⌊(n − 1)(n − 2)/6⌋ for all n ≥ 1443, and 3/2 · n(n − 3) − 9 ≤ ν₃(K_{9,n}) ≤ 9⌊(n − 1)(n − 2)/6⌋ for all n.

**K_{8,n}:** For all n ≥ 4, ν₃(K_{8,n}) is smaller than 7⌊(n − 1)(n − 2)/6⌋, by at least 1, 3 and 2 for n ≡ 0, 1 and 2 (mod 3). For all n ≥ 198 the difference is exactly 1, 3 and 2.

**K_{5,n} and K_{7,n}:** For all sufficiently large n, ν₃(K_{5,n}) = f₅(n) and ν₃(K_{7,n}) = f₇(n), and for all n these are upper bounds. Here

> f₅(n) = ⌈(71n² − 248n − 28)/228⌉ + ε₅(n) and f₇(n) = ⌈(1581n² − 4910n)/1964⌉ + ε₇(n),

where ε₅(n) = 1 for n ≡ 2 or 32 (mod 114) and ε₅(n) = 0 otherwise, and ε₇(n) is 0 or 1 and depends only on n modulo 982. The general construction gives 1/3 and 5/6 instead of 71/228 and 1581/1964 for the limits of ν₃/n².

So ν₃(K_{m,n}) is now known for every m ≤ 9 and all large n (for m = 4 by de Klerk, Pasechnik and Salazar).

**K_{m,n} with m = 4, 7, 10, 13, …:** For these fixed m, the general construction is not optimal for large n, not even asymptotically. For m = 3a + 1 and D = (6a³ − 5a² + 7a − 4)/2,

> ν₃(K_{m,n}) ≤ 3D/(3D + 2) · a(3a − 1)/12 · (n + 3D + 1)².

| Graph | Proved for all n | Asymptotic constant lim ν₃/n² |
|---|---|---|
| K_{5,n} | 71n² − 1140n ≤ 228 ν₃ and ν₃ ≤ f₅(n) | **71/228**, exact |
| K_{7,n} | 1581n² − 20622n ≤ 1964 ν₃ and ν₃ ≤ f₇(n) | **1581/1964**, exact |
| K_{8,n} | 7n² − 21n − 300 ≤ 6 ν₃ | **7/6**, exact |
| K_{m,n}, m ≥ 9 | 48 ν₃ ≥ m(m − 1)(n² − 3n − 6) | at least m(m − 1)/48 |
| K_{10,n} | the bounds above | between 1.875 and 402/203 ≈ 1.9803 |

The general construction with U(m,n) crossings is optimal for m = 6 and n ≥ 18 and for m = 9 and n ≥ 1443. For fixed m and n → ∞ it is asymptotically optimal for m = 8, but not for m = 5 (where it gives 1/3) and not for m = 4, 7, 10, 13, …

The paper is in [`paper/`](paper/three-page-crossing-numbers.pdf). The results were first published on Zenodo on 24 December 2026. All versions, further certificates and all drawings are there: [10.5281/zenodo.25609297](https://doi.org/10.5281/zenodo.25609297).

## Check it yourself

With [elan](https://github.com/leanprover/elan) installed:

```
git clone https://github.com/philipphungerlaender-coder/three-page-crossing-numbers
cd three-page-crossing-numbers
lake comparator
```

`lake comparator` needs Linux and `bubblewrap`. It builds the library, compares the theorems with `Challenge.lean`, checks the axioms and runs the Lean kernel. `lake build` alone works on every system. On two processor cores, `lake build` takes about 30 minutes and `lake comparator` about 80 minutes, with up to 3.5 GB of memory per process. On a computer with 8 GB of memory, build with at most two processes at a time (`LEAN_NUM_THREADS=2 lake build`). The library does not depend on Mathlib.

To trust the results, it is enough to read `Challenge.lean`: about 50 lines of definitions, followed by the statements.

| Theorem | Statement |
|---|---|
| `K5.crossing_number_K5n`, `K5.crossing_number_K5n_large`, `K5.limit_K5n` | bounds for all n, exact value for all sufficiently large n and limit for K_{5,n} |
| `K6.crossing_number_K6n_exact`, `K6.limit_K6n` | exact value for every n and limit for K_{6,n} |
| `K7.crossing_number_K7n`, `K7.crossing_number_K7n_large`, `K7.limit_K7n` | bounds for all n, exact value for all sufficiently large n and limit for K_{7,n} |
| `K8.crossing_number_K8n`, `K8.limit_K8n` | bounds and limit for K_{8,n} |
| `K8.crossing_number_K8n_upper`, `K8.crossing_number_K8n_exact` | better upper bound for all n ≥ 4, exact value for all n ≥ 198 |
| `K9.crossing_number_K9n`, `K9.crossing_number_K9n_exact`, `K9.limit_K9n` | bounds for all n, exact value for n ≥ 1443 and limit for K_{9,n} |
| `K9.lower_bound_general` | lower bound for all m ≥ 9 |
| `crossing_number_one_mod_three` | better upper bound for m = 4, 7, 10, 13, … and n → ∞ |
| `crossing_number_Kmn`, `limit_Kmn` | bounds for all m and n, and the limit 1/36 for m, n → ∞ |
| `crossing_number_Kmn_eq_iff` | for all sufficiently large m and n: the crossing number is U(m,n) if and only if the condition above holds |
| `crossing_number_Kmn_upper` | upper bound U(m,n) − g(m,n) for all 4 ≤ m ≤ n (g is called `gain`) |
| `crossing_number_Kmn_exact` | exact value U(m,n) − g(m,n) for all sufficiently large m ≤ n, under the condition above if m ≡ 1 (mod 3) |
| `crossings_balanced` | lower bound U(m,n) for all drawings with the same number of edges on each page at every vertex |

## How the proof works

1. A drawing of K_{m,n} is turned into a list of n types. A type records the gap between the m fixed vertices in which a vertex lies, and the pages of its m edges.
2. For every pair of types the number of forced crossings is compared with a sum of squares of integer functions. The functions were found by semidefinite programming. The Lean kernel evaluates the inequality for all pairs of types.
3. For m = 5 and m = 7 the types in a list with the fewest forced crossings satisfy additional local conditions. A case distinction then gives the exact constant. If n is large, the cases of equality show that a best list can be replaced by one with only six types, and the least cost of such a list is computed for every remainder of n modulo 114 or 982. For m = 8 there are many optimal lists of three types. A list that contains none of them satisfies a stronger inequality. If a list contains one of them, it can be removed, or all other types belong to a short list of 249 types. For this short list, searches through all lists of up to 8 types and an induction with 27 small sums of squares give the exact value.
4. For m = 6 the kernel searches through all small lists of types with few crossings. Longer lists either contain three types that can be removed, or a small list with fewer crossings than expected, and an induction gives the value for every n. For m = 9 the inequality in step 2 is sharp enough to show that the types of a drawing with few crossings lie close to one of two optimal types if n is large. For the types close to them the kernel searches through all lists of up to 7 types, and an induction with three small sums of squares gives the exact value.
5. The upper bounds come from explicit drawings: drawings with six types for m = 5 and m = 7, drawings with seven types for m = 8 and with five types for m = 4, 7, 10, 13, …, and the construction of de Klerk, Pasechnik and Salazar otherwise.
6. The lower bound for all m and n is a flag algebra proof. For fixed vertices of a drawing, squares of sums over all further vertices are combined such that the inequality holds for every drawing of K_{3,4}. The kernel checks all 5 · 3¹² such drawings. Equality holds for the subdrawings of the drawing of de Klerk, Pasechnik and Salazar. Most of the error terms disappear when every vertex is replaced by many copies. A further term measures how far the edges at the vertices are from being distributed evenly among the three pages, and it bounds the remaining error by (m + n)²/2.
7. The theorem for large m and n is a stability argument. By step 6, almost all subdrawings of K_{3,4} in a drawing with at most U(m,n) crossings satisfy the inequality with equality. Doubling a vertex and a second, small certificate show that almost all of them are subdrawings of the drawing of de Klerk, Pasechnik and Salazar. So the whole drawing is close to it, and an optimal drawing is close to it at every vertex. An inequality for four vertices, which the kernel checks in 65,124 cases, then shows that such a drawing has at least U(m,n) crossings if the condition holds. If it does not hold, the drawings in step 5 have fewer crossings.
8. For the exact value in the remaining cases, the same inequality is used in a slightly stronger form. In an optimal drawing only a bounded number of edges between opposite groups of vertices are on another page than in the drawing of de Klerk, Pasechnik and Salazar, and all of them cost crossings except for at most two. The function g counts how many crossings these two edges can save.

`BookCrossing/Num` and `BookCrossing/Check` contain the general part, `BookCrossing/K5` to `K9` the certificates, searches and main theorems for fixed m, `BookCrossing/One` the drawings for m = 4, 7, 10, 13, …, `BookCrossing/Cyclic` the evaluation for m = 8 and m = 9 and the removal of optimal triples for m = 8, `BookCrossing/Finite` the search and the induction for m = 8 and m = 9, `BookCrossing/Flag` the proof for all m and n, and `BookCrossing/Stable`, `Near`, `Optimal`, `Any`, `Full`, `Sharp`, `Value` and `Large.lean` the theorems for large m and n. The programs that produced the certificates are in [`certificates/`](certificates/README.md). They are not needed for checking. `certificates/m9/pruefe_exakt.py` and `certificates/m9/pruefe_kurz.py` (K_{9,n}), `certificates/m7/pruefe_k7.py` (K_{7,n}), `certificates/m57/pruefe_werte.py` and `certificates/m57/pruefe_k57.py` (exact values for m = 5 and m = 7), `certificates/m8/pruefe_k8.py` (K_{8,n}) and `certificates/mn/pruefe_mn.py` (all m and n) check the certificates a second time without Lean, and `certificates/m8/genau/pruefe_genau.py` checks the searches and the short list for m = 8. `certificates/stable/pruefe_stable.py`, `pruefe_lokal.py` and `pruefe_lokal_frei.py` in the same directory check the finite computations for the theorems about large m and n. `certificates/one/pruefe_familie.py` counts the crossings of the drawings for m = 8 and m = 4, 7, 10, 13, …

## Open

- What is ν₃(K_{m,n}) for large m ≡ 1 (mod 3) if n is larger than 2m (or 3m if n is divisible by 3)? Formula (4) of the paper gives better drawings. For n ≡ 2 (mod 3) a local search found nothing better than its least value in all tested cases. For the other n it is not always optimal: for K_{16,48}, for example, there is a drawing with one crossing less (`certificates/stable/search`).
- For which fixed m that do not leave the remainder 1 modulo 3 is the drawing of de Klerk, Pasechnik and Salazar asymptotically optimal for n → ∞? This is true for all but finitely many m. It is false for m = 5.
- What are the least possible values of N?

## Citation

> P. Hungerländer, *Three-page crossing numbers of complete bipartite graphs*, Zenodo, 2026, https://doi.org/10.5281/zenodo.25609297

## Use of AI

This work is the result of a cooperation between the author and a large language model, Claude (Anthropic), with Claude Opus 5.6 at the effort level Max as the main model. The author chose the research direction and decided on the steps of the work. The model was used substantially in all parts, that is, for the mathematical arguments, the programs and certificates, the formal proofs, the literature search and the text. See the section "Tool and computational resource disclosure" of the paper.

## License

Lean files and programs: Apache License 2.0. Paper: CC BY 4.0.
