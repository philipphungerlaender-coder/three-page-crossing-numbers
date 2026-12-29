import BookCrossing.Check.Blocks
/-! Drawings of `K_{8,n}` on three pages, for all `n ≥ 4`, with fewer crossings than the construction of de Klerk, Pasechnik and Salazar.
Four vertices have special types, all others are divided among the three types of the construction (up to the edges to the neighbours of the gap).
For most `n < 24` there are drawings with even fewer crossings. They use nine types (`nine`). -/
namespace BookCrossing.K8
open BookCrossing BookCrossing.Check

/-- seven types, written as gap and pages of the edges to the eight a-vertices: 0|00001100, 0|00011122, 0|01111122, 3|11102200, 6|22222011, 6|22200011, 6|22000000.
The numbers 1, 3 and 5 are the types that occur often. -/
def bplan (W : List Nat) : Plan 8 where
  c := 7
  gap x := [0, 0, 0, 3, 6, 6, 6].getD x 6
  pg x i := ([[0, 0, 0, 0, 1, 1, 0, 0], [0, 0, 0, 1, 1, 1, 2, 2], [0, 1, 1, 1, 1, 1, 2, 2], [1, 1, 1, 0, 2, 2, 0, 0], [2, 2, 2, 2, 2, 0, 1, 1], [2, 2, 2, 0, 0, 0, 1, 1], [2, 2, 0, 0, 0, 0, 0, 0]].getD x []).getD i 0
  W := W

/-- the types of the vertices for `n = k + 4` -/
def wl : Nat → List Nat
  | 0 => [0, 2, 4, 6]
  | 1 => [0, 2, 4, 6, 1]
  | 2 => [0, 2, 4, 6, 1, 5]
  | k + 3 => 1 :: 3 :: 5 :: wl k
theorem wl_length : ∀ k, (wl k).length = k + 4
  | 0 | 1 | 2 => rfl
  | k + 3 => by simp only [wl, List.length_cons, wl_length k]
theorem wl_lt : ∀ k, ∀ x, x ∈ wl k → x < 7
  | 0 | 1 | 2 => by decide
  | k + 3 => by
    intro x hx
    simp only [wl, List.mem_cons] at hx
    rcases hx with h | h | h | h
    · omega
    · omega
    · omega
    · exact wl_lt k x h

def cost (x y : Nat) : Nat := (bplan []).cost x y
theorem cost_sum : ∀ x, x < 7 → cost 1 x + cost 3 x + cost 5 x = 7 := by decide +kernel
theorem cost_triple : cost 1 3 = 0 ∧ cost 1 5 = 0 ∧ cost 3 5 = 0 := by decide +kernel
def Co (x y : Nat) : Int := (cost x y : Int)

theorem pairs_wl : ∀ k, 6 * pairs Co (wl k) = 7 * (k * k + 5 * k) + (if k % 3 = 0 then 24 else if k % 3 = 1 then 30 else 22)
  | 0 => by decide +kernel
  | 1 => by decide +kernel
  | 2 => by decide +kernel
  | k + 3 => by
    have ih := pairs_wl k
    obtain ⟨h1, h2, h3⟩ := cost_triple
    have c1 : Co 1 3 = 0 := by unfold Co; rw [h1]; rfl
    have c2 : Co 1 5 = 0 := by unfold Co; rw [h2]; rfl
    have c3 : Co 3 5 = 0 := by unfold Co; rw [h3]; rfl
    have hs : lsum (Co 1) (wl k) + (lsum (Co 3) (wl k) + lsum (Co 5) (wl k)) = 7 * (k + 4) := by
      rw [← lsum_add, ← lsum_add, lsum_congr (G := fun _ => (7 : Int)) fun x hx => by
        have := cost_sum x (wl_lt k x hx)
        show (cost 1 x : Int) + ((cost 3 x : Int) + (cost 5 x : Int)) = 7
        omega, lsum_const, wl_length]
      simp
    have e : pairs Co (wl (k + 3)) = lsum (Co 1) (wl k) + (lsum (Co 3) (wl k) + lsum (Co 5) (wl k)) + pairs Co (wl k) := by
      simp only [wl, pairs, lsum, c1, c2, c3]; omega
    rw [e, hs]
    have m : (k + 3) % 3 = k % 3 := by omega
    rw [m]
    have q : ((k + 3 : Nat) : Int) * ((k + 3 : Nat) : Int) = (k : Int) * k + 6 * k + 9 := by simp only [Int.natCast_add]; grind
    simp only [Int.natCast_add] at q ⊢
    rw [q]; omega

theorem bplan_ok (k : Nat) : (bplan (wl k)).Ok where
  pos := by show 0 < (wl k).length; rw [wl_length]; omega
  lt := wl_lt k
  mono := by show ∀ y, y < 7 → ∀ x, x < y → [0, 0, 0, 3, 6, 6, 6].getD x 6 ≤ [0, 0, 0, 3, 6, 6, 6].getD y 6; decide

/-- the number of crossings of the drawing -/
theorem crossings_better (k : Nat) : (crossings ((bplan (wl k)).drawing (k + 4)) : Int) = pairs Co (wl k) := by
  have h := bplan_ok k
  rw [crossings_eq_pairs]
  have e1 : pairs (fun p q => (cr ((bplan (wl k)).drawing (k + 4)) p q : Int)) (List.finRange (k + 4)) = pairs (fun p q : Fin (k + 4) => Co ((bplan (wl k)).cls p.val) ((bplan (wl k)).cls q.val)) (List.finRange (k + 4)) := by
    apply Int.le_antisymm
    · exact pairs_mono (R := fun p q => p < q) (fun p q hpq => by rw [Plan.cr_drawing (by decide) h (Fin.ne_of_lt hpq)]; exact Int.le_refl _) _ (List.pairwise_lt_finRange _)
    · exact pairs_mono (R := fun p q => p < q) (fun p q hpq => by rw [Plan.cr_drawing (by decide) h (Fin.ne_of_lt hpq)]; exact Int.le_refl _) _ (List.pairwise_lt_finRange _)
  rw [e1, ← pairs_map (fun p : Fin (k + 4) => (bplan (wl k)).cls p.val) Co]
  congr 1
  apply List.ext_getElem (by rw [List.length_map, List.length_finRange, wl_length])
  intro i h2 h3
  rw [List.getElem_map, List.getElem_finRange]
  show (wl k).getD (i % (wl k).length) 0 = _
  rw [Nat.mod_eq_of_lt h3, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h3]; rfl

/-- For `n ≥ 4` there is a 3-page drawing of `K_{8,n}` with fewer than `7 ⌊(n - 1) (n - 2) / 6⌋` crossings: 1 less if `n ≡ 0`, 3 less if `n ≡ 1`, and 2 less if `n ≡ 2` modulo 3. -/
theorem better (n : Nat) (hn : 4 ≤ n) : ∃ D : BookDrawing 8 n 3, crossings D + (if n % 3 = 0 then 1 else if n % 3 = 1 then 3 else 2) = 7 * ((n - 1) * (n - 2) / 6) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  refine ⟨(bplan (wl k)).drawing (k + 4), ?_⟩
  have h1 := crossings_better k
  have h2 := pairs_wl k
  rw [← h1] at h2
  have m : (k + 4) % 3 = (k % 3 + 1) % 3 := by omega
  rw [m]
  have e : (k + 4 - 1) * (k + 4 - 2) = k * k + 5 * k + 6 := by
    have e1 : k + 4 - 1 = k + 3 := by omega
    have e2 : k + 4 - 2 = k + 2 := by omega
    rw [e1, e2]; grind
  rw [e]
  have h3 : ((k * k : Nat) : Int) = (k : Int) * k := Int.natCast_mul k k
  have h4 : k * k % 3 = (k % 3) * (k % 3) % 3 := Nat.mul_mod k k 3
  have h5 : k * k % 2 = (k % 2) * (k % 2) % 2 := Nat.mul_mod k k 2
  rw [← h3] at h2
  generalize k * k = q at *
  rcases (show k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 by omega) with c | c | c <;> rcases Nat.mod_two_eq_zero_or_one k with d | d <;> rw [c] at h2 h4 ⊢ <;> rw [d] at h5 <;> simp at h2 h4 h5 ⊢ <;> omega

/-- nine types: 0|00002221, 0|00022221, 0|00022211, 0|00222211, 0|00222111, 0|02222111, 0|02221111, 0|12221111 and 4|11122000 -/
def nplan (W : List Nat) : Plan 8 where
  c := 9
  gap x := if x < 8 then 0 else 4
  pg x i := ([[0, 0, 0, 0, 2, 2, 2, 1], [0, 0, 0, 2, 2, 2, 2, 1], [0, 0, 0, 2, 2, 2, 1, 1], [0, 0, 2, 2, 2, 2, 1, 1], [0, 0, 2, 2, 2, 1, 1, 1], [0, 2, 2, 2, 2, 1, 1, 1], [0, 2, 2, 2, 1, 1, 1, 1], [1, 2, 2, 2, 1, 1, 1, 1], [1, 1, 1, 2, 2, 0, 0, 0]].getD x []).getD i 0
  W := W
/-- the types of the vertices if type `i` occurs `k_i` times -/
def nword (k : List Nat) : List Nat := (List.range 9).flatMap fun i => List.replicate (k.getD i 0) i
theorem nword_lt (k : List Nat) : ∀ x, x ∈ nword k → x < 9 := by
  intro x hx
  obtain ⟨i, hi, h⟩ := List.mem_flatMap.mp hx
  rw [(List.mem_replicate.mp h).2]; exact List.mem_range.mp hi
/-- the drawing with the multiplicities `k` -/
theorem nine (k : List Nat) (n v : Nat) (h : (nword k).length = n ∧ 0 < n ∧ pairs (nplan (nword k)).Co (nword k) = v) : ∃ D : BookDrawing 8 n 3, crossings D = v := by
  obtain ⟨rfl, h0, h1⟩ := h
  have ok : (nplan (nword k)).Ok := ⟨h0, nword_lt k, by show ∀ y, y < 9 → ∀ x, x < y → (if x < 8 then 0 else 4) ≤ (if y < 8 then 0 else 4); decide⟩
  have h2 : (crossings ((nplan (nword k)).drawing (nword k).length) : Int) = pairs (nplan (nword k)).Co (nword k) := Plan.crossings_eq (by decide) ok
  refine ⟨(nplan (nword k)).drawing (nword k).length, ?_⟩
  omega
/-- The number of crossings of the drawings in this file (0 for `n ≤ 3`). It is smaller than the number `7 ⌊(n - 1) (n - 2) / 6⌋` of crossings of the construction of de Klerk, Pasechnik and Salazar:
by the numbers in the list for `n < 24`, and by 1, 3 or 2 for `n ≡ 0, 1, 2` modulo 3 if `n ≥ 24`. -/
def formula (n : Nat) : Nat := 7 * ((n - 1) * (n - 2) / 6) - (if n < 24 then [0, 0, 0, 0, 3, 3, 1, 3, 3, 1, 4, 4, 2, 4, 4, 1, 5, 5, 2, 3, 3, 2, 4, 4].getD n 0 else if n % 3 = 0 then 1 else if n % 3 = 1 then 3 else 2)
theorem formula_large {n : Nat} (h : 24 ≤ n) : formula n = 7 * ((n - 1) * (n - 2) / 6) - (if n % 3 = 0 then 1 else if n % 3 = 1 then 3 else 2) := by
  unfold formula; rw [ite_eq_right (Nat.not_lt.mpr h)]
/-- the drawings for `4 ≤ n < 24` -/
theorem special : ∀ i : Nat, i < 20 → ∃ D : BookDrawing 8 (4 + i) 3, crossings D = formula (4 + i)
  | 0, _ => nine [1, 0, 0, 1, 0, 0, 0, 1, 1] 4 4 (by decide +kernel)
  | 1, _ => nine [1, 0, 0, 1, 0, 0, 0, 1, 2] 5 11 (by decide +kernel)
  | 2, _ => nine [1, 1, 0, 0, 0, 1, 0, 1, 2] 6 20 (by decide +kernel)
  | 3, _ => nine [1, 1, 0, 1, 0, 0, 1, 1, 2] 7 32 (by decide +kernel)
  | 4, _ => nine [1, 1, 0, 1, 0, 0, 1, 1, 3] 8 46 (by decide +kernel)
  | 5, _ => nine [1, 1, 0, 1, 1, 0, 1, 1, 3] 9 62 (by decide +kernel)
  | 6, _ => nine [2, 1, 0, 1, 1, 0, 1, 1, 3] 10 80 (by decide +kernel)
  | 7, _ => nine [2, 1, 0, 1, 1, 0, 1, 1, 4] 11 101 (by decide +kernel)
  | 8, _ => nine [2, 1, 0, 1, 1, 1, 1, 1, 4] 12 124 (by decide +kernel)
  | 9, _ => nine [2, 1, 1, 1, 1, 1, 1, 1, 4] 13 150 (by decide +kernel)
  | 10, _ => nine [2, 1, 1, 1, 1, 1, 1, 1, 5] 14 178 (by decide +kernel)
  | 11, _ => nine [2, 1, 1, 1, 1, 1, 2, 1, 5] 15 209 (by decide +kernel)
  | 12, _ => nine [3, 1, 1, 1, 1, 1, 2, 1, 5] 16 240 (by decide +kernel)
  | 13, _ => nine [3, 1, 1, 1, 1, 1, 2, 1, 6] 17 275 (by decide +kernel)
  | 14, _ => nine [3, 1, 2, 1, 1, 1, 2, 1, 6] 18 313 (by decide +kernel)
  | 15, _ => nine [3, 1, 2, 1, 1, 1, 3, 1, 6] 19 354 (by decide +kernel)
  | 16, _ => nine [3, 1, 2, 1, 1, 1, 3, 1, 7] 20 396 (by decide +kernel)
  | 17, _ => nine [4, 1, 1, 2, 1, 1, 3, 1, 7] 21 439 (by decide +kernel)
  | 18, _ => nine [4, 1, 2, 1, 2, 1, 3, 1, 7] 22 486 (by decide +kernel)
  | 19, _ => nine [4, 1, 2, 1, 2, 1, 3, 1, 8] 23 535 (by decide +kernel)
  | _ + 20, h => absurd h (by omega)
/-- For `n ≥ 4` there is a 3-page drawing of `K_{8,n}` with `formula n` crossings. -/
theorem drawing (n : Nat) (hn : 4 ≤ n) : ∃ D : BookDrawing 8 n 3, crossings D = formula n := by
  by_cases h : n < 24
  · have h1 := special (n - 4) (by omega)
    rwa [show 4 + (n - 4) = n by omega] at h1
  · obtain ⟨D, hD⟩ := better n hn
    refine ⟨D, ?_⟩
    rw [formula_large (by omega)]
    omega
end BookCrossing.K8
