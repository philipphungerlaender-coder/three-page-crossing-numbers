import BookCrossing.Check.Blocks
/-! Drawings of `K_{8,n}` on three pages, for all `n ≥ 4`, with fewer crossings than the construction of de Klerk, Pasechnik and Salazar.
Four vertices have special types, all others are divided among the three types of the construction (up to the edges to the neighbours of the gap). -/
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

/-- For `n ≥ 4` the 3-page crossing number of `K_{8,n}` is smaller than `7 ⌊(n - 1) (n - 2) / 6⌋`. -/
theorem crossing_number_K8n_upper (n c : Nat) (hn : 4 ≤ n) (h : IsBookCrossingNumber 8 n 3 c) :
    c + (if n % 3 = 0 then 1 else if n % 3 = 1 then 3 else 2) ≤ 7 * ((n - 1) * (n - 2) / 6) := by
  obtain ⟨D, hD⟩ := better n hn
  rw [← hD]; exact Nat.add_le_add_right (h.2 D) _

/-- the types of a drawing of `K_{8,23}`: eight vertices between the fourth and the fifth vertex of the first part, and fifteen vertices behind its last vertex -/
def plan23 : Plan 8 where
  c := 9
  gap x := if x = 0 then 4 else 8
  pg x i := ([[1, 1, 1, 2, 2, 0, 0, 0], [0, 0, 0, 0, 2, 2, 2, 1], [0, 0, 0, 2, 2, 2, 2, 1], [0, 0, 0, 2, 2, 2, 1, 1], [0, 0, 2, 2, 2, 2, 1, 1], [0, 0, 2, 2, 2, 1, 1, 1], [0, 2, 2, 2, 2, 1, 1, 1], [0, 2, 2, 2, 1, 1, 1, 1], [1, 2, 2, 2, 1, 1, 1, 1]].getD x []).getD i 0
  W := [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 3, 3, 4, 5, 5, 6, 7, 7, 7, 8]
/-- a drawing of `K_{8,23}` with 535 crossings, two fewer than in `better` -/
theorem drawing23 : ∃ D : BookDrawing 8 23 3, crossings D = 535 := by
  refine ⟨plan23.drawing 23, ?_⟩
  have h : plan23.Ok := ⟨by decide, by decide, by decide⟩
  have h1 : (crossings (plan23.drawing 23) : Int) = pairs plan23.Co plan23.W := Plan.crossings_eq (by decide) h
  have h2 : pairs plan23.Co plan23.W = 535 := by decide +kernel
  omega
end BookCrossing.K8
