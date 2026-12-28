# Book crossing numbers of complete bipartite graphs

[![Lean proofs](https://github.com/philipphungerlaender-coder/three-page-crossing-numbers/actions/workflows/verify.yml/badge.svg)](https://github.com/philipphungerlaender-coder/three-page-crossing-numbers/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25609297.svg)](https://doi.org/10.5281/zenodo.25609297)

**Status: proved.** All results in the first part of this page have a complete proof in Lean 4. The proofs use only the three standard axioms of Lean, and `lake comparator` confirms that they show exactly the statements in [`Challenge.lean`](Challenge.lean).

The k-page crossing number ν_k(G) is the least number of crossings in a drawing of G with all vertices on a line and every edge in one of k half-planes bounded by this line (a book drawing with k pages). Most results here are about three pages, the last two are about four to eight pages and about every number of pages.

**All m and n:** De Klerk, Pasechnik and Salazar ([arXiv:1210.2918](https://arxiv.org/abs/1210.2918)) gave a drawing of K_{m,n} for every k. For three pages it has U(m,n) = ⌊(m − 1)(m − 2)/6⌋⌊(n − 1)(n − 2)/6⌋ crossings. It is optimal up to at most (m + n)²/2 crossings:

> U(m,n) − (m + n)²/2 ≤ ν₃(K_{m,n}) ≤ U(m,n) for all m and n.

So ν₃(K_{m,n})/(m²n²) converges to **1/36** for m, n → ∞. There is also a constant C with ν₃(K_{m,n}) ≥ U(m,n) − C n²/m for all m ≤ n. A drawing in which every vertex has the same number of edges on each of the three pages has at least U(m,n) crossings.

Up to a small proportion of the vertices and edges, the drawing is the only one that attains the limit 1/36: For every ε > 0 there are δ > 0 and N such that for all m, n ≥ N every 3-page drawing of K_{m,n} with at most (1/36 + δ)m²n² crossings has the following structure. The spine, closed to a circle, can be divided into six arcs I₀, J₀, I₁, J₁, I₂, J₂ in this cyclic order, and the pages can be renamed, such that every I_i contains at least (1/3 − ε)m vertices of the part of size m, every J_j contains at least (1/3 − ε)n vertices of the part of size n, and all but at most εmn edges between these vertices in I_i and J_j are on page i + j modulo 3.

**For which m and n is the drawing optimal?** There is a number N such that for all m, n ≥ N

> ν₃(K_{m,n}) = U(m,n) if and only if neither m nor n leaves the remainder 1 modulo 3, or exactly one of them leaves the remainder 1 and the other one is divisible by 3 and smaller.

**The exact value for large m ≤ n:** There is a number N such that for all n ≥ m ≥ N

> ν₃(K_{m,n}) = U(m,n) − g(m,n),

where for m ≡ 1 (mod 3) we need n ≤ (ω_n − ε)m² with ω_n = 26/27, 17/18 and 40/33 for n ≡ 0, 1 and 2 (mod 3), for any ε > 0, and N depends on ε. This condition is best possible: if m ≡ 1 (mod 3) and n ≥ (ω_n + ε)m², then ν₃(K_{m,n}) is smaller than U(m,n) − g(m,n). If m does not leave the remainder 1 modulo 3, there is no condition on n. The number g(m,n) is defined as follows. For m ≡ 1 (mod 3) let a = ⌊m/3⌋. For i ∈ {0, 1, 2} let n₀ = ⌊n/3⌋ − i, n₁ = ⌊(n − n₀)/2⌋, n₂ = ⌈(n − n₀)/2⌉, j = n₂ − n₀, j′ = n₁ − n₀ and t = n₀(n₀ − 1)/2 + n₁(n₁ − 1)/2 + n₂(n₂ − 1)/2 − ⌊(n − 1)(n − 2)/6⌋. For integers k, l ≥ 0 let

> g_{i,k,l}(m,n) = (k + l)n₀ − a(k(k − j) + l(l − j′)) − kl + max(κ_j(k), κ_{j′}(l)) − (a² + a − 1)t,

where κ₀(k) = k(k − 1)/2, and κ_j(k) = ⌊(k − j)²/4⌋ for k ≥ j ≥ 1 and κ_j(k) = 0 for k < j.

For 4 ≤ m ≤ n the number g(m,n) is the maximum of g_{i,k,l}(m,n) over i ∈ {0, 1, 2} and all k, l ≥ 0 (for i = 0 only over k, l ≤ ⌊m/3⌋) if m ≡ 1 (mod 3), g(m,n) = 2⌊m/3⌋ − 1 if m ≡ 2 and n ≡ 1 (mod 3), and g(m,n) = 0 otherwise.

For all 4 ≤ m ≤ n the number U(m,n) − g(m,n) is an upper bound. If n ≤ 2m + 3, the maximum for m ≡ 1 (mod 3) is 2⌊n/3⌋ − 2⌊m/3⌋ − 1, max(⌊n/3⌋, 2⌊n/3⌋ − ⌊m/3⌋ − 1) and 2⌊n/3⌋ − 1 for n ≡ 0, 1 and 2 (mod 3).

For m ≡ 1 (mod 3) and larger n we know the value up to a small error. There is a constant C such that for all m ≤ n with m ≡ 1 (mod 3)

> |U(m,n) − ν₃(K_{m,n}) − n²/(6m)| ≤ C(n + n²/m²).

So for fixed m ≡ 1 (mod 3) the limit of ν₃(K_{m,n})/n² for n → ∞ is (m − 1)(m − 2)/36 − 1/(6m) + O(1/m²). For all m ≡ 1 (mod 3) with m ≥ 4 and all n the difference U(m,n) − ν₃(K_{m,n}) is at least (n − 2)²/(6m + 3) − (2m + 1)/12.

The proofs give no useful values of N, δ and the constants C.

**K_{6,n}:** ν₃(K_{6,n}) = 3⌊(n − 1)(n − 2)/6⌋ − e(n) with e(n) = 2 for n = 10, 11, e(n) = 1 for n = 4, …, 9, 13, 14, 16, 17, and e(n) = 0 for all other n. So the value is known for every n.

**K_{9,n}:** ν₃(K_{9,n}) = 9⌊(n − 1)(n − 2)/6⌋ for all n ≥ 15, and 3/2 · n(n − 3) − 7 ≤ ν₃(K_{9,n}) ≤ 9⌊(n − 1)(n − 2)/6⌋ for all n.

**K_{8,n}:** For all n ≥ 4, ν₃(K_{8,n}) is smaller than 7⌊(n − 1)(n − 2)/6⌋, by at least 1, 3 and 2 for n ≡ 0, 1 and 2 (mod 3). For all n ≥ 24 the difference is exactly 1, 3 and 2. This is best possible: ν₃(K_{8,23}) = 535, but 7⌊22 · 21/6⌋ − 2 = 537.

**K_{5,n} and K_{7,n}:** For all sufficiently large n, ν₃(K_{5,n}) = f₅(n) and ν₃(K_{7,n}) = f₇(n), and for all n these are upper bounds. Here

> f₅(n) = ⌈(71n² − 248n − 28)/228⌉ + ε₅(n) and f₇(n) = ⌈(1581n² − 4910n)/1964⌉ + ε₇(n),

where ε₅(n) = 1 for n ≡ 2 or 32 (mod 114) and ε₅(n) = 0 otherwise, and ε₇(n) is 0 or 1 and depends only on n modulo 982. The general construction gives 1/3 and 5/6 instead of 71/228 and 1581/1964 for the limits of ν₃/n².

So ν₃(K_{m,n}) is now known for every m ≤ 9 and all large n (for m = 4 by de Klerk, Pasechnik and Salazar).

**K_{m,n} with m = 4, 7, 10, 13, …:** For these fixed m, the general construction is not optimal for large n, not even asymptotically. For m = 3a + 1 and D = (6a³ − 5a² + 7a − 4)/2,

> ν₃(K_{m,n}) ≤ 3D/(3D + 2) · a(3a − 1)/12 · (n + 3D + 1)².

| Graph (three pages) | Proved for all n | Asymptotic constant lim ν₃/n² |
|---|---|---|
| K_{5,n} | 71n² − 1140n ≤ 228 ν₃ and ν₃ ≤ f₅(n) | **71/228**, exact |
| K_{7,n} | 1581n² − 20622n ≤ 1964 ν₃ and ν₃ ≤ f₇(n) | **1581/1964**, exact |
| K_{8,n} | 7n² − 21n − 70 ≤ 6 ν₃ | **7/6**, exact |
| K_{m,n}, m ≥ 9 | 48 ν₃ ≥ m(m − 1)(n² − 3n − 6), and 8 ν₃ ≥ m(m − 1)⌊(n − 1)(n − 2)/6⌋ for n ≥ 15 | at least m(m − 1)/48 |
| K_{10,n} | the bounds above | between 1.875 and 402/203 ≈ 1.9803 |

The general construction with U(m,n) crossings is optimal for m = 6 and n ≥ 18 and for m = 9 and n ≥ 15. For fixed m and n → ∞ it is asymptotically optimal for m = 8, but not for m = 5 (where it gives 1/3) and not for m = 4, 7, 10, 13, …

**Four to eight pages:** For k = 4, 5, 6, 7 and 8 pages and all m, n ≥ 200, the drawing of de Klerk, Pasechnik and Salazar has at most 1.03, 1.08, 1.15, 1.23 and 1.31 times the minimum number of crossings. For all m and n

| k | lower bound for ν_k(K_{m,n}) | upper bound |
|---|---|---|
| 4 | 0.0153 m²n² − mn(m + n − 1)/4 | m(m − 1)n(n − 1)/64 |
| 5 | 0.00934 m²n² − mn(m + n − 1)/4 | m(m − 1)n(n − 1)/100 |
| 6 | 0.0061 m²n² − mn(m + n − 1)/4 | m(m − 1)n(n − 1)/144 |
| 7 | 0.00422 m²n² − mn(m + n − 1)/4 | m(m − 1)n(n − 1)/196 |
| 8 | 0.00307 m²n² − mn(m + n − 1)/4 | m(m − 1)n(n − 1)/256 |

For m, n ≥ 200 the term mn(m + n − 1)/4 can be replaced by mn(m + n − k)/(4k). If k divides m and n, the drawing of de Klerk, Pasechnik and Salazar has exactly m²n²/(4k²) − mn(m + n − k)/(4k) crossings. The upper bound m(m − 1)n(n − 1)/(4k²) holds for every number k of pages.

**Every number of pages:** For all m, n and k ≥ 2 the drawing of de Klerk, Pasechnik and Salazar has the minimum number of crossings among all k-page drawings of K_{m,n} with the same order of the vertices on the spine. If k divides m and n, and the order of the vertices does not change under a rotation of the circle by (m + n)/k positions, then every k-page drawing with this order has at least (1 − 2/k)(T − T₀) more crossings than their drawing. Here T is the number of sets of two vertices of each part that alternate on the circle, and T₀ = (k² − 1)m²n²/(12k²) is this number for their drawing. We have T ≥ T₀, with equality only for the order in their drawing. If the order does not change under a reflection either, then this lower bound is attained. So a better drawing always needs another order of the vertices, and if k divides m and n, an order without the rotational symmetry. Moreover, ν_k(K_{m,n}) ≥ (1/(6k²) + 1/(16k³)) · m²n² − mn · max(m, n)/k for all k ≥ 2 and all m and n. So the drawing of de Klerk, Pasechnik and Salazar has less than twice the minimum number of crossings for all m, n ≥ 24k, and less than 3/2 times the minimum number for all m, n ≥ 16k². There are also constants δ > 0 and C that do not depend on k, such that ν_k(K_{m,n}) ≥ (1 + δ) · m²n²/(6k²) for all k ≥ 2 and all m, n ≥ Ck. So the number 3/2 can be replaced by a smaller one that is the same for all k. For K_{n,n} and the order in which the vertices of the two parts alternate, the minimum number of crossings for k pages is s²n² − ks²(s + 1)n + ks²(s + 1)²/2 + (k − 2)ns(s + 1)(2s + 1)/6 with s = ⌊n/k⌋.

The paper is in [`paper/`](paper/book-crossing-numbers.pdf). The results were first published on Zenodo on 24 December 2026. All versions, further certificates and all drawings are there: [10.5281/zenodo.25609297](https://doi.org/10.5281/zenodo.25609297).

## Check it yourself

With [elan](https://github.com/leanprover/elan) installed:

```
git clone https://github.com/philipphungerlaender-coder/three-page-crossing-numbers
cd three-page-crossing-numbers
lake comparator
```

`lake comparator` needs Linux and `bubblewrap`. It builds the library, compares the theorems with `Challenge.lean`, checks the axioms and runs the Lean kernel. `lake build` alone works on every system. On two processor cores, `lake build` takes about 90 minutes and `lake comparator` about 240 minutes, with up to about 4 GB of memory per process of the build and up to 6 GB for the last step of the comparator. On a computer with 8 GB of memory, build with at most two processes at a time (`LEAN_NUM_THREADS=2 lake build`). The library does not depend on Mathlib.

To trust the results, it is enough to read `Challenge.lean`: about 110 lines of definitions, followed by the statements.

| Theorem | Statement |
|---|---|
| `K5.crossing_number_K5n`, `K5.crossing_number_K5n_large`, `K5.limit_K5n` | bounds for all n, exact value for all sufficiently large n and limit for K_{5,n} |
| `K6.crossing_number_K6n_exact`, `K6.limit_K6n` | exact value for every n and limit for K_{6,n} |
| `K7.crossing_number_K7n`, `K7.crossing_number_K7n_large`, `K7.limit_K7n` | bounds for all n, exact value for all sufficiently large n and limit for K_{7,n} |
| `K8.crossing_number_K8n`, `K8.limit_K8n` | bounds and limit for K_{8,n} |
| `K8.crossing_number_K8n_upper`, `K8.crossing_number_K8n_exact` | better upper bound for all n ≥ 4, exact value for all n ≥ 24 |
| `K8.crossing_number_K8_23` | ν₃(K_{8,23}) = 535 |
| `K9.crossing_number_K9n`, `K9.crossing_number_K9n_exact`, `K9.limit_K9n` | bounds for all n, exact value for n ≥ 15 and limit for K_{9,n} |
| `K9.lower_bound_general`, `K9.lower_bound_general_exact` | lower bounds for all m ≥ 9 |
| `crossing_number_one_mod_three` | better upper bound for m = 4, 7, 10, 13, … and n → ∞ |
| `crossing_number_Kmn`, `limit_Kmn` | bounds for all m and n, and the limit 1/36 for m, n → ∞ |
| `crossing_number_Kmn_eq_iff` | for all sufficiently large m and n: the crossing number is U(m,n) if and only if the condition above holds |
| `crossing_number_Kmn_upper` | upper bound U(m,n) − g(m,n) for all 4 ≤ m ≤ n (g is called `gain`) |
| `crossing_number_Kmn_exact` | exact value U(m,n) − g(m,n) for all sufficiently large m ≤ n, with n ≤ (p/q)m² for some p/q < ω_n if m ≡ 1 (mod 3) |
| `crossing_number_Kmn_beyond` | the crossing number is smaller than U(m,n) − g(m,n) for all sufficiently large m ≤ n with m ≡ 1 (mod 3) and n ≥ (p/q)m² for some p/q > ω_n |
| `crossing_number_Kmn_threshold` | for large m ≡ 1 (mod 3) the numbers with i = 0 in the definition of g suffice up to about n = δ_n m², but not for larger n, where δ_n = 4 − 8√2/3 = 0.2287… if n ≢ 2 (mod 3) and δ_n = 4/9 if n ≡ 2 (mod 3) |
| `crossing_number_Kmn_error` | lower bound U(m,n) − C n²/m for all m ≤ n |
| `crossing_number_one_mod_three_all`, `crossing_number_one_mod_three_order` | the difference to U(m,n) for m ≡ 1 (mod 3): n²/(6m) up to C(n + n²/m²) for all m ≤ n, explicit lower bound for all n |
| `almost_optimal_Kmn` | every drawing with at most (1/36 + δ)m²n² crossings has the structure of the drawing of de Klerk, Pasechnik and Salazar, up to a small proportion of the vertices and edges |
| `crossings_balanced` | lower bound U(m,n) for all drawings with the same number of edges on each page at every vertex |
| `crossing_number_four_pages`, `crossing_number_five_pages`, `crossing_number_six_pages`, `crossing_number_seven_pages`, `crossing_number_eight_pages` | bounds for four to eight pages |
| `crossing_number_pages_large` | four to eight pages and m, n ≥ 200: lower bounds with the smaller error term mn(m + n − k)/(4k) |
| `crossing_number_pages_upper_classes`, `crossing_number_pages_ratio` | the number of crossings of the drawing of de Klerk, Pasechnik and Salazar for every number of pages, and the factors 1.03, 1.08, 1.15, 1.23 and 1.31 for four to eight pages and m, n ≥ 200 |
| `crossing_number_class_order` | every number of pages: the drawing of de Klerk, Pasechnik and Salazar is optimal among all drawings with the same order of the vertices |
| `alternations_periodic`, `crossing_number_periodic` | orders with a k-fold rotational symmetry, if k divides m and n: a lower bound with the number of alternating sets of four vertices, and the minimum number of crossings if there is a reflection as well |
| `crossing_number_alternating` | every number of pages: the minimum number of crossings for K_{n,n} and the alternating order |
| `crossing_number_pages_lower`, `crossing_number_pages_double`, `crossing_number_pages_three_halves` | every number k ≥ 2 of pages: lower bound (1/(6k²) + 1/(16k³)) · m²n² − mn · max(m, n)/k, and the factors 2 for m, n ≥ 24k and 3/2 for m, n ≥ 16k² |
| `crossing_number_pages_gap` | constants δ = 1/D > 0 and C such that the crossing number is at least (1 + δ) · m²n²/(6k²) for all numbers k ≥ 2 of pages and all m, n ≥ Ck |
| `crossing_number_two_pages` | two pages: ν₂(K_{m,n}) = ⌊m/2⌋⌊(m − 1)/2⌋⌊n/2⌋⌊(n − 1)/2⌋ (this also follows from the proof of the Zarankiewicz conjecture by OpenAI) |
| `crossing_number_pages_upper`, `exists_crossing_number_pages` | upper bound for every number of pages; the crossing numbers exist |

## How the proof works

1. A drawing of K_{m,n} is turned into a list of n types. A type records the gap between the m fixed vertices in which a vertex lies, and the pages of its m edges.
2. For every pair of types the number of forced crossings is compared with a sum of squares of integer functions. The functions were found by semidefinite programming. The Lean kernel evaluates the inequality for all pairs of types.
3. For m = 5 and m = 7 the types in a list with the fewest forced crossings satisfy additional local conditions. A case distinction then gives the exact constant. If n is large, the cases of equality show that a best list can be replaced by one with only six types, and the least cost of such a list is computed for every remainder of n modulo 114 or 982. For m = 8 there are many optimal lists of three types. A list that contains none of them satisfies stronger inequalities. For lists of at most 38 types they are not strong enough for real weights. There the proof also uses that every type occurs an integer number of times: it chooses a type that is close to equality with all others, and distinguishes cases for the short list of the types that are possible then. The proof removes the optimal triples from a list. If every triple has at least two additional crossings with the remaining list, the inequalities are sufficient. Otherwise all remaining types except for at most one belong to a short list of 249 types. For this short list, searches through all lists of up to 8 types and an induction with 27 small sums of squares give the exact value.
4. For m = 6 the kernel searches through all small lists of types with few crossings. Longer lists either contain three types that can be removed, or a small list with fewer crossings than expected, and an induction gives the value for every n. For m = 9 all optimal lists of three types are removed first. A list without such triples satisfies a stronger inequality. It is sufficient unless the list has at most two crossings more than expected with one of the triples. In this case its types belong to short lists, for which small sums of squares, a search through all lists of up to 7 types and an induction give the exact value.
5. The upper bounds come from explicit drawings: drawings with six types for m = 5 and m = 7, drawings with seven types for m = 8 (nine types for n = 23) and with five types for m = 4, 7, 10, 13, …, and the construction of de Klerk, Pasechnik and Salazar otherwise.
6. The lower bound for all m and n is a flag algebra proof. For fixed vertices of a drawing, squares of sums over all further vertices are combined such that the inequality holds for every drawing of K_{3,4}. The kernel checks all 5 · 3¹² such drawings. Equality holds for the subdrawings of the drawing of de Klerk, Pasechnik and Salazar. Most of the error terms disappear when every vertex is replaced by many copies. A further term measures how far the edges at the vertices are from being distributed evenly among the three pages, and it bounds the remaining error by (m + n)²/2.
7. The theorems for large m and n are stability arguments. By step 6, almost all subdrawings of K_{3,4} in a drawing with at most (1/36 + δ)m²n² crossings satisfy the inequality with equality if δ is small. Doubling a vertex and a second, small certificate show that almost all of them are subdrawings of the drawing of de Klerk, Pasechnik and Salazar. So the whole drawing is close to it, and an optimal drawing is close to it at every vertex.
8. An inequality for two vertices of each part, which the kernel checks in 65,124 cases, then gives the number of crossings of an optimal drawing up to a few terms. Only few edges between opposite groups of vertices are on another page than in the drawing of de Klerk, Pasechnik and Salazar, and all of them cost crossings except for the ones at two corners. The number g(m,n) is the largest number of crossings that k edges at one corner and l edges at the other one can save. For m ≡ 1 (mod 3) and larger n it is better if the three groups of the larger part do not have almost the same size. Up to about n = ω_n m² three possibilities remain (i = 0, 1, 2 in the definition of g). From there on drawings in which one group has ⌊n/3⌋ − 3 vertices are better. For larger n the same estimates still give the difference to U(m,n) up to an error of at most C(n + n²/m²).
9. The lower bounds for four to eight pages are flag algebra proofs, too, but for one page at a time. The inequality contains a weight for every edge of K_{4,4}. If the inequalities for all pages of a drawing are added, the weights add up to the same number for every drawing. For every number of pages the kernel checks 10 · 2¹⁶ = 655,360 cases. A small additional term, which measures how unevenly the edges at the vertices are distributed among the pages, gives the smaller error term for m, n ≥ 200.
10. The theorem on a fixed order of the vertices is not computer-assisted. For one page and a fixed order, a skew-symmetric bilinear form on a space of polynomials vanishes on a subspace that is large if there are few crossings. This gives a lower bound that is a sum over the edges. The method is taken from the proofs of the Zarankiewicz conjecture and of the Harary–Hill conjecture by OpenAI. If the bounds for all pages are added, the drawing of de Klerk, Pasechnik and Salazar attains the sum. The lower bound for every number of pages and every order combines this bound with the inequality for one page from the paper on [complete graphs](https://github.com/philipphungerlaender-coder/k-page-crossing-number). The better factor that is the same for all numbers of pages has a separate proof. For few pages it uses the bound above, and for many pages it only counts: if the simple bound m²n²/(6k²) were almost sharp, then for almost every edge the vertices behind one end and the vertices before the other end would form almost the same sequence with the two parts exchanged, and this is impossible.

`BookCrossing/Num` and `BookCrossing/Check` contain the general part, `BookCrossing/K5` to `K9` the certificates, searches and main theorems for fixed m, `BookCrossing/One` and `BookCrossing/Ratio` the drawings for m = 4, 7, 10, 13, …, `BookCrossing/Cyclic` the evaluation for m = 8 and m = 9, the case distinctions for short lists of types with m = 8 and the removal of optimal triples, `BookCrossing/Finite` the search and the induction for m = 8 and m = 9, `BookCrossing/Flag` the proof for all m and n, and `BookCrossing/Stable`, `Near`, `Optimal`, `Quad`, `Few`, `Surplus`, `Wide`, `Square`, `Ratio`, `Gain.lean`, `Large.lean`, `Error.lean` and `Stability.lean` the theorems for large m and n. `BookCrossing/OnePage` contains the proof for four to eight pages, `BookCrossing/Order` the proof for a fixed order of the vertices, `BookCrossing/Every` the lower bound for every number of pages, and `BookCrossing/Beyond` the better factor that is the same for all numbers of pages. The programs that produced the certificates are in [`certificates/`](certificates/README.md). They are not needed for checking. `certificates/m9/pruefe_k9.py` (K_{9,n}), `certificates/m7/pruefe_k7.py` (K_{7,n}), `certificates/m57/pruefe_werte.py` and `certificates/m57/pruefe_k57.py` (exact values for m = 5 and m = 7), `certificates/m8/pruefe_k8.py` and `certificates/m8/listen/pruefe_listen.py` (K_{8,n}), `certificates/mn/pruefe_mn.py` (all m and n) and `certificates/one_page/pruefe_eine_seite.py` (four to eight pages) check the certificates a second time without Lean, and `certificates/m8/genau/pruefe_genau.py` checks the searches and the short list for m = 8. `certificates/stable/pruefe_stable.py` and `pruefe_lokal.py` in the same directory check the finite computations for the theorems about large m and n. `certificates/one/pruefe_familie.py`, `certificates/stable/pruefe_klassen.py` and `certificates/stable/stairs.py` count the crossings of the drawings for m = 8 and m = 4, 7, 10, 13, …

## Open

- What is the exact value of ν₃(K_{m,n}) for large m ≡ 1 (mod 3) and n > ω_n m²?
- For which fixed m that do not leave the remainder 1 modulo 3 is the drawing of de Klerk, Pasechnik and Salazar asymptotically optimal for n → ∞? This is true for all but finitely many m. It is false for m = 5.
- What are the least possible values of N?
- Is the drawing of de Klerk, Pasechnik and Salazar asymptotically optimal for every number k ≥ 4 of pages, that is, does ν_k(K_{m,n})/(m²n²) converge to 1/(4k²) for m, n → ∞? A better drawing needs another order of the vertices.

## Citation

> P. Hungerländer, *Book crossing numbers of complete bipartite graphs*, Zenodo, 2026, https://doi.org/10.5281/zenodo.25609297

## Use of AI

The author initiated and directed this work, and he decided which questions were pursued and which results are in the paper. The large language model Claude Opus 5.6 (Anthropic) developed most of the mathematical arguments, wrote the programs and the Lean proof, computed the certificates, searched the literature and drafted the text. The other arguments come mainly from earlier work, which is cited in the paper. Smaller parts were done with Claude Opus 5.5. In separate sessions Claude Fable 5.2 (Anthropic) checked earlier versions and a draft. The author assumes responsibility for all content. Details are in the section "Tool and computational resource disclosure" of the paper.

## License

Lean files and programs: Apache License 2.0. Paper: CC BY 4.0.
