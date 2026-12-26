/-!
# Three-page crossing numbers of complete bipartite graphs: the statements

This file contains only the definitions and the statements, without proofs. The proofs are in the library `BookCrossing`.
`lake comparator` checks that the library proves exactly these statements and uses only the three standard axioms of Lean
(configuration in `comparator.json`).

A 3-page book drawing of `K_{m,n}` places all `m + n` vertices on a line and draws every edge in one of three half-planes bounded by the line.
`IsBookCrossingNumber m n 3 c` says that `c` is the least possible number of crossings.

* `K_{6,n}`: the crossing number is `3 ⌊(n - 1) (n - 2) / 6⌋` for `n ≤ 3`, `n = 12`, `n = 15` and all `n ≥ 18`, and smaller by `1` or `2` for the other twelve values of `n`.
* `K_{9,n}`: the crossing number is `9 ⌊(n - 1) (n - 2) / 6⌋` for all `n ≥ 1443`, and at most `12` smaller for all `n`.
* `K_{8,n}`: for all large `n` the crossing number is `7 ⌊(n - 1) (n - 2) / 6⌋` minus `1`, `3` or `2` for `n ≡ 0, 1, 2` modulo `3`, and it is at most this number for all `n ≥ 4`.
* `K_{5,n}` and `K_{7,n}`: the crossing number is asymptotically `71 / 228 * n ^ 2` and `1581 / 1964 * n ^ 2`.
* `K_{m,n}` with `m = 4, 7, 10, 13, ...`: the general upper bound `⌊(m - 1) (m - 2) / 6⌋ ⌊(n - 1) (n - 2) / 6⌋` is not optimal for large `n`, not even asymptotically.
* `K_{m,n}` with `m ≥ 9`: at least `m (m - 1) (n ^ 2 - 3 n - 6) / 48` crossings.
* `K_{m,n}` for all `m` and `n`: at least `0.0275 m ^ 2 n ^ 2 - m n (m + n) / 4 + m n / 4` and at most `⌊(m - 1) (m - 2) / 6⌋ ⌊(n - 1) (n - 2) / 6⌋` crossings.
  For `m, n ≥ 100` at least `0.0275 m ^ 2 n ^ 2 - m n (m + n) / 12 + m n / 4` crossings.

In the statements, `/` between natural numbers is the division rounded down.
-/
namespace BookCrossing

/-! ## Definitions -/

/-- A book drawing of `K_{m,n}` with `k` pages: pairwise different positions for all vertices on the spine and a page for every edge. -/
structure BookDrawing (m n k : Nat) where
  /-- positions of the `m` vertices of the first part -/
  a : Fin m → Nat
  /-- positions of the `n` vertices of the second part -/
  b : Fin n → Nat
  a_inj : ∀ i j, a i = a j → i = j
  b_inj : ∀ p q, b p = b q → p = q
  ab : ∀ i p, a i ≠ b p
  /-- the page of the edge between `a i` and `b p` -/
  page : Fin m → Fin n → Fin k

/-- The chords with endpoints `x, y` and `u, v` alternate: one of `u, v` lies strictly between `x` and `y`, the other one strictly outside. -/
def Alternate (x y u v : Nat) : Prop :=
  (min x y < u ∧ u < max x y ∧ (v < min x y ∨ max x y < v)) ∨ (min x y < v ∧ v < max x y ∧ (u < min x y ∨ max x y < u))

instance (x y u v : Nat) : Decidable (Alternate x y u v) := by unfold Alternate; infer_instance

/-- `∑ i : Fin n, F i` -/
def sumFin (n : Nat) (F : Fin n → Nat) : Nat := ((List.finRange n).map F).sum

/-- Number of crossings: pairs of edges `a i – b p`, `a j – b q` with `p < q` on the same page whose endpoints alternate.
(Edges with a common endpoint never cross, so every crossing pair is counted exactly once.) -/
def crossings {m n k : Nat} (D : BookDrawing m n k) : Nat :=
  sumFin n fun p => sumFin n fun q => if p < q then
    sumFin m fun i => sumFin m fun j => if D.page i p = D.page j q ∧ Alternate (D.a i) (D.b p) (D.a j) (D.b q) then 1 else 0
  else 0

/-- `c` is the `k`-page crossing number of `K_{m,n}`: some drawing has `c` crossings and no drawing has fewer. -/
def IsBookCrossingNumber (m n k c : Nat) : Prop :=
  (∃ D : BookDrawing m n k, crossings D = c) ∧ ∀ D : BookDrawing m n k, c ≤ crossings D

/-! ## Statements -/

/-- The 3-page crossing number `c` of `K_{5,n}` satisfies `71 n² - 1140 n ≤ 228 c ≤ 71 (n + 113)²`. -/
theorem K5.crossing_number_K5n (n c : Nat) (h : IsBookCrossingNumber 5 n 3 c) :
    71 * (n * n) ≤ 228 * c + 1140 * n ∧ 228 * c ≤ 71 * ((n + 113) * (n + 113)) := sorry

/-- `c / n²` converges to `71 / 228`. -/
theorem K5.limit_K5n (ε : Rat) (hε : 0 < ε) : ∃ N : Nat, ∀ n : Nat, N ≤ n → ∀ c : Nat, IsBookCrossingNumber 5 n 3 c →
    71 / 228 - ε < (c : Rat) / ((n : Rat) * n) ∧ (c : Rat) / ((n : Rat) * n) < 71 / 228 + ε := sorry

/-- The 3-page crossing number of `K_{6,n}` is `3 ⌊(n - 1) (n - 2) / 6⌋` minus 2 for `n = 10, 11`, minus 1 for `n = 4, ..., 9, 13, 14, 16, 17`, and minus 0 for all other `n`. -/
theorem K6.crossing_number_K6n_exact (n c : Nat) (h : IsBookCrossingNumber 6 n 3 c) :
    c + (if n = 10 ∨ n = 11 then 2 else if (4 ≤ n ∧ n ≤ 9) ∨ n = 13 ∨ n = 14 ∨ n = 16 ∨ n = 17 then 1 else 0) = 3 * ((n - 1) * (n - 2) / 6) := sorry

/-- `c / n²` converges to `1 / 2`. -/
theorem K6.limit_K6n (ε : Rat) (hε : 0 < ε) : ∃ N : Nat, ∀ n : Nat, N ≤ n → ∀ c : Nat, IsBookCrossingNumber 6 n 3 c →
    1 / 2 - ε < (c : Rat) / ((n : Rat) * n) ∧ (c : Rat) / ((n : Rat) * n) < 1 / 2 + ε := sorry

/-- The 3-page crossing number `c` of `K_{7,n}` satisfies `1581 n² - 20622 n ≤ 1964 c ≤ 1581 (n + 981)²`. -/
theorem K7.crossing_number_K7n (n c : Nat) (h : IsBookCrossingNumber 7 n 3 c) :
    1581 * (n * n) ≤ 1964 * c + 20622 * n ∧ 1964 * c ≤ 1581 * ((n + 981) * (n + 981)) := sorry

/-- `c / n²` converges to `1581 / 1964`. -/
theorem K7.limit_K7n (ε : Rat) (hε : 0 < ε) : ∃ N : Nat, ∀ n : Nat, N ≤ n → ∀ c : Nat, IsBookCrossingNumber 7 n 3 c →
    1581 / 1964 - ε < (c : Rat) / ((n : Rat) * n) ∧ (c : Rat) / ((n : Rat) * n) < 1581 / 1964 + ε := sorry

/-- The 3-page crossing number `c` of `K_{8,n}` satisfies `(7 n² - 84 n) / 6 ≤ c ≤ 7 ⌊(n - 1) (n - 2) / 6⌋`. -/
theorem K8.crossing_number_K8n (n c : Nat) (h : IsBookCrossingNumber 8 n 3 c) :
    7 * (n * n) ≤ 6 * c + 84 * n ∧ c ≤ 7 * ((n - 1) * (n - 2) / 6) := sorry

/-- `c / n²` converges to `7 / 6`. -/
theorem K8.limit_K8n (ε : Rat) (hε : 0 < ε) : ∃ N : Nat, ∀ n : Nat, N ≤ n → ∀ c : Nat, IsBookCrossingNumber 8 n 3 c →
    7 / 6 - ε < (c : Rat) / ((n : Rat) * n) ∧ (c : Rat) / ((n : Rat) * n) < 7 / 6 + ε := sorry

/-- For every `n ≥ 4` the 3-page crossing number `c` of `K_{8,n}` is smaller than `7 ⌊(n - 1) (n - 2) / 6⌋`:
by at least 1 if `n ≡ 0`, by at least 3 if `n ≡ 1`, and by at least 2 if `n ≡ 2` modulo 3. -/
theorem K8.crossing_number_K8n_upper (n c : Nat) (hn : 4 ≤ n) (h : IsBookCrossingNumber 8 n 3 c) :
    c + (if n % 3 = 0 then 1 else if n % 3 = 1 then 3 else 2) ≤ 7 * ((n - 1) * (n - 2) / 6) := sorry

/-- For all sufficiently large `n` the 3-page crossing number `c` of `K_{8,n}` is `7 ⌊(n - 1) (n - 2) / 6⌋ - r` with `r = 1` if `n ≡ 0`, `r = 3` if `n ≡ 1`, and `r = 2` if `n ≡ 2` modulo 3. -/
theorem K8.crossing_number_K8n_large : ∃ N : Nat, ∀ n c : Nat, N ≤ n → IsBookCrossingNumber 8 n 3 c →
    c + (if n % 3 = 0 then 1 else if n % 3 = 1 then 3 else 2) = 7 * ((n - 1) * (n - 2) / 6) := sorry

/-- The 3-page crossing number `c` of `K_{9,n}` satisfies `(3 n² - 9 n - 18) / 2 ≤ c ≤ 9 ⌊(n - 1) (n - 2) / 6⌋`. -/
theorem K9.crossing_number_K9n (n c : Nat) (h : IsBookCrossingNumber 9 n 3 c) :
    3 * (n * n) ≤ 2 * c + 9 * n + 18 ∧ c ≤ 9 * ((n - 1) * (n - 2) / 6) := sorry

/-- For `n ≥ 1443` the 3-page crossing number of `K_{9,n}` is `9 ⌊(n - 1) (n - 2) / 6⌋`. -/
theorem K9.crossing_number_K9n_exact (n c : Nat) (hn : 1443 ≤ n) (h : IsBookCrossingNumber 9 n 3 c) :
    c = 9 * ((n - 1) * (n - 2) / 6) := sorry

/-- `c / n²` converges to `3 / 2`. -/
theorem K9.limit_K9n (ε : Rat) (hε : 0 < ε) : ∃ N : Nat, ∀ n : Nat, N ≤ n → ∀ c : Nat, IsBookCrossingNumber 9 n 3 c →
    3 / 2 - ε < (c : Rat) / ((n : Rat) * n) ∧ (c : Rat) / ((n : Rat) * n) < 3 / 2 + ε := sorry

/-- Every 3-page drawing of `K_{m,n}` with `m = d + 9` has at least `m (m - 1) (n² - 3 n - 6) / 48` crossings. -/
theorem K9.lower_bound_general (n d : Nat) (D : BookDrawing (d + 9) n 3) :
    (d + 9) * (d + 9 - 1) * (n * n) ≤ 48 * crossings D + (d + 9) * (d + 9 - 1) * (3 * n + 6) := sorry

/-- Let `m = 3 a + 1` with `a ≥ 1`, and let `D = (6 a³ - 5 a² + 7 a - 4) / 2`. The 3-page crossing number `c` of `K_{m,n}` satisfies
`c ≤ 3 D / (3 D + 2) * (a (3 a - 1) / 12) * (n + 3 D + 1)²`. The general upper bound in `crossing_number_Kmn` is about `a (3 a - 1) / 12 * n²`, so it is not asymptotically optimal for these `m`. -/
theorem crossing_number_one_mod_three (a n c D : Nat) (ha : 1 ≤ a) (hD : 2 * D + 5 * (a * a) + 4 = 6 * (a * a * a) + 7 * a) (h : IsBookCrossingNumber (3 * a + 1) n 3 c) :
    4 * (3 * D + 2) * c ≤ a * (3 * a - 1) * D * ((n + 3 * D + 1) * (n + 3 * D + 1)) := sorry

/-- If `m ≥ 4` leaves the remainder 1 modulo 3, and if `n ≥ 4` is not divisible by 3 or `n > m`, then the 3-page crossing number of `K_{m,n}` is smaller than
`⌊(m - 1) (m - 2) / 6⌋ ⌊(n - 1) (n - 2) / 6⌋`. -/
theorem crossing_number_one_mod_three_lt (m n c : Nat) (hm : m % 3 = 1) (hm4 : 4 ≤ m) (hn : 4 ≤ n) (h3 : n % 3 ≠ 0 ∨ m < n) (h : IsBookCrossingNumber m n 3 c) :
    c + (if n % 3 = 1 then n / 3 else if n % 3 = 2 then 2 * (n / 3) - 1 else 2 * (n / 3 - m / 3) - 1) ≤ (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) := sorry

/-- The 3-page crossing number `c` of `K_{m,n}` satisfies `0.0275 m² n² - m n (m + n) / 4 + m n / 4 ≤ c ≤ ⌊(m - 1) (m - 2) / 6⌋ ⌊(n - 1) (n - 2) / 6⌋`. -/
theorem crossing_number_Kmn (m n c : Nat) (h : IsBookCrossingNumber m n 3 c) :
    11 * (m * m * (n * n)) + 100 * (m * n) ≤ 400 * c + 100 * (m * n * (m + n)) ∧ c ≤ (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) := sorry

/-- For `m ≥ 100` and `n ≥ 100` the 3-page crossing number `c` of `K_{m,n}` satisfies `0.0275 m² n² - m n (m + n) / 12 + m n / 4 ≤ c`. -/
theorem crossing_number_Kmn_large (m n c : Nat) (hm : 100 ≤ m) (hn : 100 ≤ n) (h : IsBookCrossingNumber m n 3 c) :
    33 * (m * m * (n * n)) + 300 * (m * n) ≤ 1200 * c + 100 * (m * n * (m + n)) := sorry

/-- For large `m` and `n`, the quotient `c / (m² n²)` lies between `0.0275 - ε` and `1 / 36 = 0.02777…`. -/
theorem limit_Kmn (ε : Rat) (hε : 0 < ε) : ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → ∀ c : Nat, IsBookCrossingNumber m n 3 c →
    11 / 400 - ε < (c : Rat) / ((m : Rat) * m * ((n : Rat) * n)) ∧ (c : Rat) / ((m : Rat) * m * ((n : Rat) * n)) ≤ 1 / 36 := sorry

/-- The crossing numbers in these statements exist. -/
theorem exists_crossing_number (m n : Nat) : ∃ c, IsBookCrossingNumber m n 3 c := sorry
theorem K5.exists_crossing_number (n : Nat) : ∃ c, IsBookCrossingNumber 5 n 3 c := sorry
theorem K6.exists_crossing_number (n : Nat) : ∃ c, IsBookCrossingNumber 6 n 3 c := sorry
theorem K7.exists_crossing_number (n : Nat) : ∃ c, IsBookCrossingNumber 7 n 3 c := sorry
theorem K8.exists_crossing_number (n : Nat) : ∃ c, IsBookCrossingNumber 8 n 3 c := sorry
theorem K9.exists_crossing_number (n : Nat) : ∃ c, IsBookCrossingNumber 9 n 3 c := sorry

end BookCrossing
