/-!
# Book crossing numbers of complete bipartite graphs: the statements

This file contains only the definitions and the statements, without proofs. The proofs are in the library `BookCrossing`.
`lake comparator` checks that the library proves exactly these statements and uses only the three standard axioms of Lean
(configuration in `comparator.json`).

A `k`-page book drawing of `K_{m,n}` places all `m + n` vertices on a line and draws every edge in one of `k` half-planes bounded by the line.
`IsBookCrossingNumber m n k c` says that `c` is the least possible number of crossings, that is, the `k`-page crossing number.

Three pages:

* `K_{6,n}`: the crossing number is `3 ⌊(n - 1) (n - 2) / 6⌋` for `n ≤ 3`, `n = 12`, `n = 15` and all `n ≥ 18`, and smaller by `1` or `2` for the other twelve values of `n`.
* `K_{9,n}`: the crossing number is `9 ⌊(n - 1) (n - 2) / 6⌋` for all `n ≥ 15`, and at most `10` smaller for all `n`.
* `K_{8,n}`: for all `n ≥ 39` the crossing number is `7 ⌊(n - 1) (n - 2) / 6⌋` minus `1`, `3` or `2` for `n ≡ 0, 1, 2` modulo `3`, and it is at most this number for all `n ≥ 4`.
* `K_{5,n}` and `K_{7,n}`: for all large `n` the crossing number is `K5.formula n` and `K7.formula n` (defined below), and it is at most this number for all `n`.
  It is asymptotically `71 / 228 * n ^ 2` and `1581 / 1964 * n ^ 2`.
* `K_{m,n}` with `m = 4, 7, 10, 13, ...`: the general upper bound `⌊(m - 1) (m - 2) / 6⌋ ⌊(n - 1) (n - 2) / 6⌋` is not optimal for large `n`, not even asymptotically.
* `K_{m,n}` with `m ≥ 9`: at least `m (m - 1) (n ^ 2 - 3 n - 6) / 48` crossings, and at least `m (m - 1) / 8 * ⌊(n - 1) (n - 2) / 6⌋` if `n ≥ 15`.
* `K_{m,n}` for all `m` and `n`: at most `U = ⌊(m - 1) (m - 2) / 6⌋ ⌊(n - 1) (n - 2) / 6⌋` and at least `U - (m + n) ^ 2 / 2` crossings.
  So the crossing number divided by `m ^ 2 n ^ 2` converges to `1 / 36` for `m, n → ∞`.
  Up to few vertices and edges, the drawing of de Klerk, Pasechnik and Salazar is the only one that almost attains this limit.
* `K_{m,n}` for all large `m` and `n`: the crossing number is exactly `U` if and only if neither `m` nor `n` leaves the remainder 1 modulo 3,
  or exactly one of them leaves the remainder 1 and the other one is divisible by 3 and smaller.
* `K_{m,n}` for all large `m ≤ n`: the crossing number is exactly `U - gain m n`, where `gain m n` is given by a formula (defined below).
  Only if `m` leaves the remainder 1 modulo 3, we need a condition: `n ≤ 7 m ^ 2 / 8`. For all `4 ≤ m ≤ n` the crossing number is at most `U - gain m n`.
  For these `m`, the formula is a maximum over the possible sizes of three groups. Groups of almost the same size suffice as long as `n / m ^ 2` is less than `4 - 8 √2 / 3 = 0.2287…` (or less than `4 / 9` if `n` leaves the remainder 2 modulo 3). For larger `n` they do not suffice.
* `K_{m,n}` for all `m ≤ n`: the crossing number is at least `U - C n ^ 2 / m` with a constant `C`.
* `K_{m,n}` for all `m ≤ n`, where `m` leaves the remainder 1 modulo 3: `U` minus the crossing number is `n ^ 2 / (6 m)`, up to an error of at most `C (n + n ^ 2 / m ^ 2)` with a constant `C`.
  For all these `m ≥ 4` and all `n` the crossing number is at most `U - (n - 2) ^ 2 / (6 m + 3) + (2 m + 1) / 12`.
* A drawing of `K_{m,n}` in which every vertex has the same number of edges on each of the three pages has at least `U` crossings.

More pages:

* For every number `k` of pages the crossing number is at most `m (m - 1) n (n - 1) / (4 k ^ 2)`.
* For `k = 4, 5, 6, 7, 8` pages the crossing number is at least `c m ^ 2 n ^ 2 - m n (m + n - 1) / 4` with `c = 0.0153, 0.00934, 0.0061, 0.00422, 0.00307`.

In the statements, `/` between natural numbers or integers is the division rounded down.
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

/-- `(71 n² - 248 n - 28) / 228` rounded up, and one more if `n` leaves the remainder 2 or 32 modulo 114 -/
def K5.formula (n : Nat) : Int := (71 * ((n * n : Nat) : Int) - 248 * n - 28 + 227) / 228 + (if n % 114 = 2 ∨ n % 114 = 32 then 1 else 0)

/-- a number with 982 binary digits, of which 423 are 1; see `K7.formula` -/
def K7.excess : Nat := 0x37b6d64b49edb6b6d00b416da4b6d4da4b2da426c099036425b484d89b670530c4d99b230ce0eed952280d802244c3224541b25283624c8992360a506c491b05283624c8992360a526c1512261912200d80a254dbb8398626ccd918650736c8d9096d213604c81b212da692d95b692db416805b6b6dbc96935b6f6

/-- `(1581 n² - 4910 n) / 1964` rounded up, and one more if the binary digit number `n % 982` of `K7.excess` is 1 (the last digit has the number 0) -/
def K7.formula (n : Nat) : Int := (1581 * ((n * n : Nat) : Int) - 4910 * n + 1963) / 1964 + (if Nat.testBit K7.excess (n % 982) then 1 else 0)

/-- `k (k - 1) / 2` for `e = 0`, and `⌊(k - e) ^ 2 / 4⌋` for `e ≥ 1` (this is 0 for `k ≤ e`) -/
def bonus (e k : Nat) : Nat := if e = 0 then k * (k - 1) / 2 else (k - e) * (k - e) / 4

/-- The number of crossings saved by a drawing for `m ≡ 1 (mod 3)`, compared with `⌊(m - 1) (m - 2) / 6⌋ ⌊(n - 1) (n - 2) / 6⌋`. One group of the second part has `n0 = n / 3 - i` vertices, the other two groups
have `n1 = ⌊(n - n0) / 2⌋` and `n2 = ⌈(n - n0) / 2⌉` vertices, and `k` and `l` are the numbers of edges on another page at the two corners. -/
def saving (m n i k l : Nat) : Int :=
  let a : Int := (m / 3 : Nat)
  let n0 := n / 3 - i; let n1 := (n - n0) / 2; let n2 := (n - n0 + 1) / 2
  (k + l) * n0 - a * (k * ((k : Int) - (n2 - n0 : Nat)) + l * ((l : Int) - (n1 - n0 : Nat))) - k * l + (max (bonus (n2 - n0) k) (bonus (n1 - n0) l) : Nat)
    - (a * a + a - 1) * ((n0 * (n0 - 1) / 2 + n1 * (n1 - 1) / 2 + n2 * (n2 - 1) / 2 : Nat) - ((n - 1) * (n - 2) / 6 : Nat))

/-- the maximum of `F 0, F 1, …, F r` -/
def maxUpTo (F : Nat → Int) : Nat → Int
  | 0 => F 0
  | r + 1 => max (maxUpTo F r) (F (r + 1))

/-- How many crossings are saved compared with `⌊(m - 1) (m - 2) / 6⌋ ⌊(n - 1) (n - 2) / 6⌋`; here `m ≤ n`. For `m ≡ 1 (mod 3)` this is the maximum of `saving m n i k l` over `i ≤ 2` and all `k, l`, where `k, l ≤ m / 3` if `i = 0`. -/
def gain (m n : Nat) : Nat :=
  if m % 3 = 1 then (maxUpTo (fun i => maxUpTo (fun k => maxUpTo (fun l => saving m n i k l) (if i = 0 then m / 3 else n)) (if i = 0 then m / 3 else n)) 2).toNat
  else if m % 3 = 2 ∧ n % 3 = 1 then 2 * (m / 3) - 1
  else 0

/-- The six positions `c 0, …, c 5` divide the circle into six arcs with the numbers 0 to 5 in cyclic order, and `arc c r x` is the number of the arc that contains the position `x`:
it is `r` at the left end of the line and increases by 1 (modulo 6) at each of the six positions. -/
def arc (c : Fin 6 → Nat) (r x : Nat) : Nat := (r + sumFin 6 fun t => if c t ≤ x then 1 else 0) % 6

/-- Every vertex has the same number of edges on each of the three pages. -/
def Balanced {m n : Nat} (D : BookDrawing m n 3) : Prop :=
  (∀ (i : Fin m) (k : Fin 3), 3 * sumFin n (fun p => if D.page i p = k then 1 else 0) = n) ∧
    ∀ (p : Fin n) (k : Fin 3), 3 * sumFin m (fun i => if D.page i p = k then 1 else 0) = m

/-! ## Statements -/

/-- The 3-page crossing number `c` of `K_{5,n}` satisfies `(71 n² - 1140 n) / 228 ≤ c ≤ K5.formula n`. -/
theorem K5.crossing_number_K5n (n c : Nat) (h : IsBookCrossingNumber 5 n 3 c) :
    71 * (n * n) ≤ 228 * c + 1140 * n ∧ (c : Int) ≤ K5.formula n := sorry

/-- For all sufficiently large `n` the 3-page crossing number of `K_{5,n}` is `K5.formula n`. -/
theorem K5.crossing_number_K5n_large : ∃ N : Nat, ∀ n c : Nat, N ≤ n → IsBookCrossingNumber 5 n 3 c → (c : Int) = K5.formula n := sorry

/-- `c / n²` converges to `71 / 228`. -/
theorem K5.limit_K5n (ε : Rat) (hε : 0 < ε) : ∃ N : Nat, ∀ n : Nat, N ≤ n → ∀ c : Nat, IsBookCrossingNumber 5 n 3 c →
    71 / 228 - ε < (c : Rat) / ((n : Rat) * n) ∧ (c : Rat) / ((n : Rat) * n) < 71 / 228 + ε := sorry

/-- The 3-page crossing number of `K_{6,n}` is `3 ⌊(n - 1) (n - 2) / 6⌋` minus 2 for `n = 10, 11`, minus 1 for `n = 4, ..., 9, 13, 14, 16, 17`, and minus 0 for all other `n`. -/
theorem K6.crossing_number_K6n_exact (n c : Nat) (h : IsBookCrossingNumber 6 n 3 c) :
    c + (if n = 10 ∨ n = 11 then 2 else if (4 ≤ n ∧ n ≤ 9) ∨ n = 13 ∨ n = 14 ∨ n = 16 ∨ n = 17 then 1 else 0) = 3 * ((n - 1) * (n - 2) / 6) := sorry

/-- `c / n²` converges to `1 / 2`. -/
theorem K6.limit_K6n (ε : Rat) (hε : 0 < ε) : ∃ N : Nat, ∀ n : Nat, N ≤ n → ∀ c : Nat, IsBookCrossingNumber 6 n 3 c →
    1 / 2 - ε < (c : Rat) / ((n : Rat) * n) ∧ (c : Rat) / ((n : Rat) * n) < 1 / 2 + ε := sorry

/-- The 3-page crossing number `c` of `K_{7,n}` satisfies `(1581 n² - 20622 n) / 1964 ≤ c ≤ K7.formula n`. -/
theorem K7.crossing_number_K7n (n c : Nat) (h : IsBookCrossingNumber 7 n 3 c) :
    1581 * (n * n) ≤ 1964 * c + 20622 * n ∧ (c : Int) ≤ K7.formula n := sorry

/-- For all sufficiently large `n` the 3-page crossing number of `K_{7,n}` is `K7.formula n`. -/
theorem K7.crossing_number_K7n_large : ∃ N : Nat, ∀ n c : Nat, N ≤ n → IsBookCrossingNumber 7 n 3 c → (c : Int) = K7.formula n := sorry

/-- `c / n²` converges to `1581 / 1964`. -/
theorem K7.limit_K7n (ε : Rat) (hε : 0 < ε) : ∃ N : Nat, ∀ n : Nat, N ≤ n → ∀ c : Nat, IsBookCrossingNumber 7 n 3 c →
    1581 / 1964 - ε < (c : Rat) / ((n : Rat) * n) ∧ (c : Rat) / ((n : Rat) * n) < 1581 / 1964 + ε := sorry

/-- The 3-page crossing number `c` of `K_{8,n}` satisfies `(7 n² - 21 n - 73) / 6 ≤ c ≤ 7 ⌊(n - 1) (n - 2) / 6⌋`. -/
theorem K8.crossing_number_K8n (n c : Nat) (h : IsBookCrossingNumber 8 n 3 c) :
    7 * (n * n) ≤ 6 * c + 21 * n + 73 ∧ c ≤ 7 * ((n - 1) * (n - 2) / 6) := sorry

/-- `c / n²` converges to `7 / 6`. -/
theorem K8.limit_K8n (ε : Rat) (hε : 0 < ε) : ∃ N : Nat, ∀ n : Nat, N ≤ n → ∀ c : Nat, IsBookCrossingNumber 8 n 3 c →
    7 / 6 - ε < (c : Rat) / ((n : Rat) * n) ∧ (c : Rat) / ((n : Rat) * n) < 7 / 6 + ε := sorry

/-- For every `n ≥ 4` the 3-page crossing number `c` of `K_{8,n}` is smaller than `7 ⌊(n - 1) (n - 2) / 6⌋`:
by at least 1 if `n ≡ 0`, by at least 3 if `n ≡ 1`, and by at least 2 if `n ≡ 2` modulo 3. -/
theorem K8.crossing_number_K8n_upper (n c : Nat) (hn : 4 ≤ n) (h : IsBookCrossingNumber 8 n 3 c) :
    c + (if n % 3 = 0 then 1 else if n % 3 = 1 then 3 else 2) ≤ 7 * ((n - 1) * (n - 2) / 6) := sorry

/-- For `n ≥ 39` the 3-page crossing number `c` of `K_{8,n}` is `7 ⌊(n - 1) (n - 2) / 6⌋ - r` with `r = 1` if `n ≡ 0`, `r = 3` if `n ≡ 1`, and `r = 2` if `n ≡ 2` modulo 3. -/
theorem K8.crossing_number_K8n_exact (n c : Nat) (hn : 39 ≤ n) (h : IsBookCrossingNumber 8 n 3 c) :
    c + (if n % 3 = 0 then 1 else if n % 3 = 1 then 3 else 2) = 7 * ((n - 1) * (n - 2) / 6) := sorry

/-- The 3-page crossing number `c` of `K_{9,n}` satisfies `(3 n² - 9 n - 14) / 2 ≤ c ≤ 9 ⌊(n - 1) (n - 2) / 6⌋`. -/
theorem K9.crossing_number_K9n (n c : Nat) (h : IsBookCrossingNumber 9 n 3 c) :
    3 * (n * n) ≤ 2 * c + 9 * n + 14 ∧ c ≤ 9 * ((n - 1) * (n - 2) / 6) := sorry

/-- For `n ≥ 15` the 3-page crossing number of `K_{9,n}` is `9 ⌊(n - 1) (n - 2) / 6⌋`. -/
theorem K9.crossing_number_K9n_exact (n c : Nat) (hn : 15 ≤ n) (h : IsBookCrossingNumber 9 n 3 c) :
    c = 9 * ((n - 1) * (n - 2) / 6) := sorry

/-- `c / n²` converges to `3 / 2`. -/
theorem K9.limit_K9n (ε : Rat) (hε : 0 < ε) : ∃ N : Nat, ∀ n : Nat, N ≤ n → ∀ c : Nat, IsBookCrossingNumber 9 n 3 c →
    3 / 2 - ε < (c : Rat) / ((n : Rat) * n) ∧ (c : Rat) / ((n : Rat) * n) < 3 / 2 + ε := sorry

/-- Every 3-page drawing of `K_{m,n}` with `m = d + 9` has at least `m (m - 1) (n² - 3 n - 6) / 48` crossings. -/
theorem K9.lower_bound_general (n d : Nat) (D : BookDrawing (d + 9) n 3) :
    (d + 9) * (d + 9 - 1) * (n * n) ≤ 48 * crossings D + (d + 9) * (d + 9 - 1) * (3 * n + 6) := sorry

/-- For `n ≥ 15` every 3-page drawing of `K_{m,n}` with `m = d + 9` has at least `m (m - 1) / 8 * ⌊(n - 1) (n - 2) / 6⌋` crossings. -/
theorem K9.lower_bound_general_exact (n : Nat) (hn : 15 ≤ n) (d : Nat) (D : BookDrawing (d + 9) n 3) :
    (d + 9) * (d + 9 - 1) * ((n - 1) * (n - 2) / 6) ≤ 8 * crossings D := sorry

/-- Let `m = 3 a + 1` with `a ≥ 1`, and let `D = (6 a³ - 5 a² + 7 a - 4) / 2`. The 3-page crossing number `c` of `K_{m,n}` satisfies
`c ≤ 3 D / (3 D + 2) * (a (3 a - 1) / 12) * (n + 3 D + 1)²`. The general upper bound in `crossing_number_Kmn` is about `a (3 a - 1) / 12 * n²`, so it is not asymptotically optimal for these `m`. -/
theorem crossing_number_one_mod_three (a n c D : Nat) (ha : 1 ≤ a) (hD : 2 * D + 5 * (a * a) + 4 = 6 * (a * a * a) + 7 * a) (h : IsBookCrossingNumber (3 * a + 1) n 3 c) :
    4 * (3 * D + 2) * c ≤ a * (3 * a - 1) * D * ((n + 3 * D + 1) * (n + 3 * D + 1)) := sorry

/-- With `U = ⌊(m - 1) (m - 2) / 6⌋ ⌊(n - 1) (n - 2) / 6⌋`, the 3-page crossing number `c` of `K_{m,n}` satisfies `U - (m + n)² / 2 ≤ c ≤ U`. -/
theorem crossing_number_Kmn (m n c : Nat) (h : IsBookCrossingNumber m n 3 c) :
    2 * ((m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6)) ≤ 2 * c + (m + n) * (m + n) ∧ c ≤ (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) := sorry

/-- For all sufficiently large `m` and `n`, the 3-page crossing number of `K_{m,n}` is `⌊(m - 1) (m - 2) / 6⌋ ⌊(n - 1) (n - 2) / 6⌋` if and only if
neither `m` nor `n` leaves the remainder 1 modulo 3, or exactly one of them leaves the remainder 1 and the other one is divisible by 3 and smaller. -/
theorem crossing_number_Kmn_eq_iff : ∃ N : Nat, ∀ m n c : Nat, N ≤ m → N ≤ n → IsBookCrossingNumber m n 3 c →
    (c = (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) ↔
      (m % 3 ≠ 1 ∧ n % 3 ≠ 1) ∨ (m % 3 = 1 ∧ n % 3 = 0 ∧ n < m) ∨ (n % 3 = 1 ∧ m % 3 = 0 ∧ m < n)) := sorry

/-- For all `4 ≤ m ≤ n`, the 3-page crossing number of `K_{m,n}` is at most `⌊(m - 1) (m - 2) / 6⌋ ⌊(n - 1) (n - 2) / 6⌋ - gain m n`. -/
theorem crossing_number_Kmn_upper (m n c : Nat) (hm : 4 ≤ m) (hmn : m ≤ n) (h : IsBookCrossingNumber m n 3 c) :
    c + gain m n ≤ (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) := sorry

/-- For all sufficiently large `m ≤ n`, the 3-page crossing number of `K_{m,n}` is `⌊(m - 1) (m - 2) / 6⌋ ⌊(n - 1) (n - 2) / 6⌋ - gain m n` if `m` does not leave the remainder 1 modulo 3 or if `n ≤ 7 m² / 8`. -/
theorem crossing_number_Kmn_exact : ∃ N : Nat, ∀ m n c : Nat, N ≤ m → m ≤ n → m % 3 ≠ 1 ∨ 8 * n ≤ 7 * (m * m) → IsBookCrossingNumber m n 3 c →
    c + gain m n = (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) := sorry

/-- When do groups of almost the same size (`i = 0`) suffice? The threshold for `n / m²` is `4 - 8 √2 / 3 = 0.2287…` if `n` leaves the remainder 0 or 1 modulo 3, and `4 / 9` if `n` leaves the remainder 2.
For all sufficiently large `m ≤ n` with `m ≡ 1 (mod 3)`: if `n ≤ (p / q) m²` with `p / q` below the threshold, the 3-page crossing number of `K_{m,n}` is `⌊(m - 1) (m - 2) / 6⌋ ⌊(n - 1) (n - 2) / 6⌋ - saving m n 0 k l` for suitable `k, l ≤ m / 3`;
if `n ≥ (p / q) m²` with `p / q` above the threshold, it is smaller than each of these numbers. For `p ≤ q`, the inequality `72 p q < 16 q² + 9 p²` means that `p / q` is below `4 - 8 √2 / 3`. -/
theorem crossing_number_Kmn_threshold (p q : Nat) : ∃ N : Nat, ∀ m n c : Nat, N ≤ m → m ≤ n → m % 3 = 1 → IsBookCrossingNumber m n 3 c →
    (q * n ≤ p * (m * m) → (n % 3 ≠ 2 ∧ p < q ∧ 72 * (p * q) < 16 * (q * q) + 9 * (p * p)) ∨ (n % 3 = 2 ∧ 9 * p < 4 * q) →
      ∃ k l : Nat, k ≤ m / 3 ∧ l ≤ m / 3 ∧ c + saving m n 0 k l = ((m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) : Nat)) ∧
    (p * (m * m) ≤ q * n → (n % 3 ≠ 2 ∧ 16 * (q * q) + 9 * (p * p) < 72 * (p * q)) ∨ (n % 3 = 2 ∧ 4 * q < 9 * p) →
      ∀ k l : Nat, k ≤ m / 3 → l ≤ m / 3 → c + saving m n 0 k l < ((m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) : Nat)) := sorry

/-- There is a constant `C` such that for all `m ≤ n` the 3-page crossing number `c` of `K_{m,n}` satisfies `c ≥ U - C n² / m` with `U = ⌊(m - 1) (m - 2) / 6⌋ ⌊(n - 1) (n - 2) / 6⌋`. -/
theorem crossing_number_Kmn_error : ∃ C : Nat, ∀ m n c : Nat, m ≤ n → IsBookCrossingNumber m n 3 c →
    m * ((m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6)) ≤ m * c + C * (n * n) := sorry

/-- There is a constant `C` such that for all `m ≤ n` with `m ≡ 1 (mod 3)` the 3-page crossing number `c` of `K_{m,n}` satisfies `|U - c - n² / (6 m)| ≤ (C / 6) (n + n² / m²)` with
`U = ⌊(m - 1) (m - 2) / 6⌋ ⌊(n - 1) (n - 2) / 6⌋`. Both inequalities are multiplied by `6 m²`. -/
theorem crossing_number_one_mod_three_all : ∃ C : Nat, ∀ m n c : Nat, m % 3 = 1 → m ≤ n → IsBookCrossingNumber m n 3 c →
    6 * (m * m) * ((m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6)) ≤ 6 * (m * m) * c + m * (n * n) + C * (m * m * n + n * n) ∧
    6 * (m * m) * c + m * (n * n) ≤ 6 * (m * m) * ((m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6)) + C * (m * m * n + n * n) := sorry

/-- If `m ≥ 4` leaves the remainder 1 modulo 3, then the 3-page crossing number `c` of `K_{m,n}` satisfies `c ≤ U - (n - 2)² / (6 m + 3) + (2 m + 1) / 12` with the same number `U`. -/
theorem crossing_number_one_mod_three_order (m n c : Nat) (hm : m % 3 = 1) (hm4 : 4 ≤ m) (h : IsBookCrossingNumber m n 3 c) :
    12 * (2 * m + 1) * c + 4 * ((n - 2) * (n - 2)) ≤ 12 * (2 * m + 1) * ((m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6)) + (2 * m + 1) * (2 * m + 1) := sorry

/-- For large `m` and `n`, the quotient `c / (m² n²)` lies between `1 / 36 - ε` and `1 / 36`: the limit is `1 / 36`. -/
theorem limit_Kmn (ε : Rat) (hε : 0 < ε) : ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → ∀ c : Nat, IsBookCrossingNumber m n 3 c →
    1 / 36 - ε < (c : Rat) / ((m : Rat) * m * ((n : Rat) * n)) ∧ (c : Rat) / ((m : Rat) * m * ((n : Rat) * n)) ≤ 1 / 36 := sorry

/-- Stability: the drawing of de Klerk, Pasechnik and Salazar is essentially the only one that is asymptotically optimal. For every `T` there is an `N` such that for all `m, n ≥ N` and every 3-page drawing of `K_{m,n}`
with at most `(1 + 1 / N) m² n² / 36` crossings the circle can be divided into six arcs with the following properties. Let `A_i` consist of the vertices of the first part in the arc `2 i`, and `B_j` of the vertices of the second part in the arc `2 j + 1`.
Every `A_i` has at least `(1/3 - 1/T) m` elements, and every `B_j` has at least `(1/3 - 1/T) n` elements. If the pages are renamed suitably (by `s`), then all but at most `m n / T` edges between `A_i` and `B_j` are on page `i + j` (modulo 3). -/
theorem almost_optimal_Kmn (T : Nat) : ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → ∀ D : BookDrawing m n 3, 36 * N * crossings D ≤ (N + 1) * (m * m * (n * n)) →
    ∃ (c : Fin 6 → Nat) (r : Nat) (s : Fin 3 → Fin 3), (∀ x y, s x = s y → x = y) ∧
      (∀ j : Fin 3, T * m ≤ 3 * T * sumFin m (fun i => if arc c r (D.a i) = 2 * j then 1 else 0) + 3 * m ∧
        T * n ≤ 3 * T * sumFin n (fun p => if arc c r (D.b p) = 2 * j + 1 then 1 else 0) + 3 * n) ∧
      T * sumFin m (fun i => sumFin n fun p => if arc c r (D.a i) % 2 = 0 ∧ arc c r (D.b p) % 2 = 1 ∧ (s (D.page i p)).val ≠ (arc c r (D.a i) / 2 + arc c r (D.b p) / 2) % 3 then 1 else 0) ≤ m * n := sorry

/-- If every vertex has the same number of edges on each of the three pages, then there are at least `⌊(m - 1) (m - 2) / 6⌋ ⌊(n - 1) (n - 2) / 6⌋` crossings. -/
theorem crossings_balanced (m n : Nat) (D : BookDrawing m n 3) (h : Balanced D) : (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) ≤ crossings D := sorry

/-- For every number `k` of pages the crossing number is at most `(1 / k²) (m choose 2) (n choose 2)` (de Klerk, Pasechnik and Salazar). -/
theorem crossing_number_pages_upper (m n k c : Nat) (hk : 0 < k) (h : IsBookCrossingNumber m n k c) : 4 * (k * k) * c ≤ m * (m - 1) * (n * (n - 1)) := sorry

/-- The 4-page crossing number `c` of `K_{m,n}` satisfies `0.0153 m² n² - m n (m + n) / 4 + m n / 4 ≤ c ≤ m (m - 1) n (n - 1) / 64`. -/
theorem crossing_number_four_pages (m n c : Nat) (h : IsBookCrossingNumber m n 4 c) :
    153 * (m * m * (n * n)) + 2500 * (m * n) ≤ 10000 * c + 2500 * (m * n * (m + n)) ∧ 64 * c ≤ m * (m - 1) * (n * (n - 1)) := sorry

/-- The 5-page crossing number `c` of `K_{m,n}` satisfies `0.00934 m² n² - m n (m + n) / 4 + m n / 4 ≤ c ≤ m (m - 1) n (n - 1) / 100`. -/
theorem crossing_number_five_pages (m n c : Nat) (h : IsBookCrossingNumber m n 5 c) :
    467 * (m * m * (n * n)) + 12500 * (m * n) ≤ 50000 * c + 12500 * (m * n * (m + n)) ∧ 100 * c ≤ m * (m - 1) * (n * (n - 1)) := sorry

/-- The 6-page crossing number `c` of `K_{m,n}` satisfies `0.0061 m² n² - m n (m + n) / 4 + m n / 4 ≤ c ≤ m (m - 1) n (n - 1) / 144`. -/
theorem crossing_number_six_pages (m n c : Nat) (h : IsBookCrossingNumber m n 6 c) :
    61 * (m * m * (n * n)) + 2500 * (m * n) ≤ 10000 * c + 2500 * (m * n * (m + n)) ∧ 144 * c ≤ m * (m - 1) * (n * (n - 1)) := sorry

/-- The 7-page crossing number `c` of `K_{m,n}` satisfies `0.00422 m² n² - m n (m + n) / 4 + m n / 4 ≤ c ≤ m (m - 1) n (n - 1) / 196`. -/
theorem crossing_number_seven_pages (m n c : Nat) (h : IsBookCrossingNumber m n 7 c) :
    211 * (m * m * (n * n)) + 12500 * (m * n) ≤ 50000 * c + 12500 * (m * n * (m + n)) ∧ 196 * c ≤ m * (m - 1) * (n * (n - 1)) := sorry

/-- The 8-page crossing number `c` of `K_{m,n}` satisfies `0.00307 m² n² - m n (m + n) / 4 + m n / 4 ≤ c ≤ m (m - 1) n (n - 1) / 256`. -/
theorem crossing_number_eight_pages (m n c : Nat) (h : IsBookCrossingNumber m n 8 c) :
    307 * (m * m * (n * n)) + 25000 * (m * n) ≤ 100000 * c + 25000 * (m * n * (m + n)) ∧ 256 * c ≤ m * (m - 1) * (n * (n - 1)) := sorry

/-- The crossing numbers in these statements exist. -/
theorem exists_crossing_number_pages (m n k : Nat) (hk : 0 < k) : ∃ c, IsBookCrossingNumber m n k c := sorry

end BookCrossing
