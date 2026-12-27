import BookCrossing.Order.Alternating
/-! # Drawings in which the vertices of the two parts alternate: the drawing

The vertices have the positions `0, 1, …, 2 n - 1`. The `n` edges whose ends have the same sum modulo `2 n` do not cross. We put such sets of parallel edges on the pages, with consecutive sums on every page. -/
namespace BookCrossing.Order
open BookCrossing
variable {n k s : Nat}

/-- the number of the set of parallel edges that contains the edge between the positions `2 i` and `2 p + 1` -/
def par (n i p : Nat) : Nat := if i + p < n then i + p else i + p - n
/-- the place of the edge in its set: the numbers of vertices on the two sides of the edge are `2 z` and `2 (n - 1 - z)` -/
def pla (n i p : Nat) : Nat := if i + p < n then (if i ≤ p then p - i else i - p - 1) else if i ≤ p then n - 1 - (p - i) else n - 1 - (i - p - 1)
/-- the condition for a crossing if `d` is the difference of the numbers of the two sets -/
def Tri (n d z w : Nat) : Prop := z < w + d ∧ w < z + d ∧ d ≤ z + w ∧ z + w + d + 2 ≤ 2 * n
instance (n d z w : Nat) : Decidable (Tri n d z w) := by unfold Tri; infer_instance
def dist (c c' : Nat) : Nat := (c - c') + (c' - c)

theorem par_pla_lt {i p : Nat} (hi : i < n) (hp : p < n) : par n i p < n ∧ pla n i p < n := by
  unfold par pla; split <;> split <;> omega
/-- the two ends of an edge in their order -/
theorem ends {i p : Nat} (hi : i < n) (hp : p < n) : ∃ l r, l < r ∧ r < 2 * n ∧ (l = 2 * i ∧ r = 2 * p + 1 ∨ l = 2 * p + 1 ∧ r = 2 * i) ∧
    ((2 * par n i p + 1 = l + r ∧ 2 * pla n i p + 1 + l = r) ∨ (2 * par n i p + 1 + 2 * n = l + r ∧ 2 * n + l = 2 * pla n i p + 1 + r)) := by
  unfold par pla
  by_cases h1 : i + p < n <;> by_cases h2 : i ≤ p <;> simp only [h1, h2, ite_true, ite_false]
  · exact ⟨2 * i, 2 * p + 1, by omega⟩
  · exact ⟨2 * p + 1, 2 * i, by omega⟩
  · exact ⟨2 * i, 2 * p + 1, by omega⟩
  · exact ⟨2 * p + 1, 2 * i, by omega⟩
theorem par_pla_inj {i p j q : Nat} (hi : i < n) (hp : p < n) (hj : j < n) (hq : q < n) (h : par n i p = par n j q) (h' : pla n i p = pla n j q) : i = j ∧ p = q := by
  obtain ⟨l, r, _, _, h1, h2⟩ := ends hi hp
  obtain ⟨l', r', _, _, h3, h4⟩ := ends hj hq
  rw [← h, ← h'] at h4
  omega
theorem alternate_par {i p j q : Nat} (hi : i < n) (hp : p < n) (hj : j < n) (hq : q < n) :
    Alternate (2 * i) (2 * p + 1) (2 * j) (2 * q + 1) ↔ Tri n (dist (par n i p) (par n j q)) (pla n i p) (pla n j q) := by
  obtain ⟨l, r, h1, h2, h3, h4⟩ := ends hi hp
  obtain ⟨l', r', h5, h6, h7, h8⟩ := ends hj hq
  have h9 := par_pla_lt hi hp
  have h10 := par_pla_lt hj hq
  have e : Alternate (2 * i) (2 * p + 1) (2 * j) (2 * q + 1) ↔ (l < l' ∧ l' < r ∧ r < r') ∨ (l' < l ∧ l < r' ∧ r' < r) := by
    unfold Alternate
    rcases h3 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases h7 with ⟨e3, e4⟩ | ⟨e3, e4⟩ <;> subst e1 e2 e3 e4 <;> omega
  rw [e]
  clear e h3 h7
  unfold Tri dist
  generalize par n i p = c at *
  generalize pla n i p = z at *
  generalize par n j q = c' at *
  generalize pla n j q = w at *
  rcases Nat.lt_or_ge c c' with h11 | h11 <;> rcases h4 with h4 | h4 <;> rcases h8 with h8 | h8 <;> omega

/-! ### Crossings between two sets of parallel edges -/
theorem count_Tri {d : Nat} (hd : 1 ≤ d) (h : 2 * d ≤ n) : S n (fun z => S n fun w => if Tri n d z w then 1 else 0) = 2 * d * (n - d) - n := by
  have h1 : ∀ z, z < n → S n (fun w => if Tri n d z w then 1 else 0) = if z < d then 2 * (z : Int) else if z + d < n then 2 * d - 1 else 2 * n - 2 - 2 * z := fun z hz => by
    have h2 : ∀ w, (if Tri n d z w then 1 else 0 : Int) = if (if z < d then d - z else z + 1 - d) ≤ w ∧ w < (if z + d < n then z + d else 2 * n - 1 - d - z) then 1 else 0 := fun w => by
      have h3 : Tri n d z w ↔ (if z < d then d - z else z + 1 - d) ≤ w ∧ w < (if z + d < n then z + d else 2 * n - 1 - d - z) := by
        unfold Tri; split <;> split <;> omega
      by_cases h4 : Tri n d z w
      · rw [ite_eq_left h4, ite_eq_left (h3.1 h4)]
      · rw [ite_eq_right h4, ite_eq_right fun h5 => h4 (h3.2 h5)]
    rw [S_ext h2, S_count]
    split <;> split <;> first | omega | (split <;> omega)
  rw [S_congr h1]
  clear h1
  obtain ⟨m, rfl⟩ : ∃ m, n = d + m + d := ⟨n - 2 * d, by omega⟩
  obtain ⟨F, hF⟩ : ∃ F : Nat → Int, F = fun z => if z < d then 2 * (z : Int) else if z + d < d + m + d then 2 * d - 1 else 2 * (d + m + d : Nat) - 2 - 2 * z := ⟨_, rfl⟩
  have e1 : S d F = 2 * S d (fun z => (z : Int) + 1) - 2 * d := by
    rw [S_congr (G := fun z => 2 * ((z : Int) + 1) - 2) fun z hz => by rw [hF]; dsimp only; rw [ite_eq_left hz]; omega, S_sub, S_mul, S_const]; omega
  have e2 : S m (fun i => F (d + i)) = m * (2 * d - 1) := by
    rw [S_congr (G := fun _ => 2 * (d : Int) - 1) fun z hz => by rw [hF]; dsimp only; rw [ite_eq_right (by omega), ite_eq_left (by omega)], S_const]
  have e3 : S d (fun i => F (d + m + i)) = 2 * S d (fun z => (d : Int) - z) - 2 * d := by
    rw [S_congr (G := fun z => 2 * ((d : Int) - z) - 2) fun z hz => by rw [hF]; dsimp only; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega, S_sub, S_mul, S_const]; omega
  rw [← hF, S_append, S_append, e1, e2, e3, S_up, S_down]
  push_cast; grind

/-- twice the number of crossings between two sets of parallel edges with the difference `d` of their numbers, counted for ordered pairs of sets -/
def cro (n d : Nat) : Int := if d = 0 then 0 else 2 * d * (n - d) - n
theorem S_cro (n : Nat) : ∀ h : Nat, 3 * S h (fun u => cro n (h - u)) = 3 * n * (h * h) - h * (h + 1) * (2 * h + 1)
  | 0 => by simp [S]
  | h + 1 => by
    rw [S_succ', S_ext (G := fun u => cro n (h - u)) fun u => by rw [Nat.add_sub_add_right], Int.mul_add, S_cro n h, cro, ite_eq_right (by omega)]
    push_cast; grind
/-- `h` consecutive sets of parallel edges on a page -/
theorem count_page (n : Nat) : ∀ h : Nat, 3 * S h (fun u => S h fun u' => cro n (dist u u')) = h * (h - 1) * (n * (2 * h - 1) - h * (h + 1))
  | 0 => by simp [S]
  | h + 1 => by
    have h1 := S_cro n h
    have h2 : S h (fun u => cro n (dist u h)) = S h fun u => cro n (h - u) := S_congr fun u hu => by unfold dist; rw [show u - h + (h - u) = h - u by omega]
    have h3 : S h (fun u => cro n (dist h u)) = S h fun u => cro n (h - u) := S_congr fun u hu => by unfold dist; rw [show h - u + (u - h) = h - u by omega]
    have h4 : cro n (dist h h) = 0 := by unfold dist cro; rw [ite_eq_left (by omega)]
    have h5 := count_page n h
    simp only [S_succ, S_add]
    rw [h2, h3, h4]
    push_cast; grind
end BookCrossing.Order
