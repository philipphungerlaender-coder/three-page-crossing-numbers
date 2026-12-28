import BookCrossing.Order.Reflection
/-! # The drawing for an order of the vertices with a rotational symmetry and a reflection -/
namespace BookCrossing.Order
open BookCrossing
variable {m n k p q : Nat}

/-- the number of b-vertices before the position `t` -/
def bBefore (D : BookDrawing m n k) (t : Nat) : Nat := sumFin n fun p => if D.b p < t then 1 else 0
theorem bBefore_a {D : BookDrawing m n k} {K : Circ m n} {x y : Nat → Nat} (hS : Sorted D K x y) {a : Nat} (ha : a < m) : bBefore D (D.a ⟨x a, hS.ha a ha⟩) = K.da a := by
  have d1 : K.da a ≤ n := Circ.d_le (Nat.le_of_lt (K.pa_bound ha))
  have h1 : ((bBefore D (D.a ⟨x a, hS.ha a ha⟩) : Nat) : Int) = S n fun b => if 0 ≤ b ∧ b < K.da a then 1 else 0 := by
    unfold bBefore
    rw [sumFin_S _ (fun l => if posB D l < posA D (x a) then 1 else 0) fun l => by rw [posB_eq D l.isLt, posA_eq D (hS.ha a ha)]; split <;> rfl, ← hS.sb]
    refine S_congr fun b hb => ?_
    have := hS.ab a b ha hb; have := K.pa_ne_pb a b; have := posA_ne D (hS.ha a ha) (hS.hb b hb)
    have : K.pb b < K.pa a ↔ b < K.da a := K.pb_lt
    split <;> split <;> omega
  rw [S_count] at h1; omega
theorem bBefore_b {D : BookDrawing m n k} {K : Circ m n} {x y : Nat → Nat} (hS : Sorted D K x y) {b : Nat} (hb : b < n) : bBefore D (D.b ⟨y b, hS.hb b hb⟩) = b := by
  have h1 : ((bBefore D (D.b ⟨y b, hS.hb b hb⟩) : Nat) : Int) = S n fun b' => if 0 ≤ b' ∧ b' < b then 1 else 0 := by
    unfold bBefore
    rw [sumFin_S _ (fun l => if posB D l < posB D (y b) then 1 else 0) fun l => by rw [posB_eq D l.isLt, posB_eq D (hS.hb b hb)]; split <;> rfl, ← hS.sb]
    refine S_congr fun b' hb' => ?_
    have := hS.bb b' b hb' hb
    have : K.pb b' < K.pb b ↔ b' < b := K.pb_mono
    split <;> split <;> omega
  rw [S_count] at h1; omega
/-- the drawing with the same order of the vertices: the numbers `g + b + κ` in a block of `q` consecutive numbers belong to the same page -/
def bandDrawing (hk : 0 < k) (q κ : Nat) (D : BookDrawing m n k) : BookDrawing m n k :=
  { D with page := fun i p => ⟨blk k q (bBefore D (D.a i) + bBefore D (D.b p) + κ), Nat.mod_lt _ hk⟩ }
theorem crk_congr (K : Circ m n) {pg pg' : Nat → Nat → Nat} (h : ∀ a b, a < m → b < n → pg a b = pg' a b) : crk K pg = crk K pg' :=
  S_congr fun b hb => S_congr fun b' hb' => S_congr fun a ha => S_congr fun a' ha' => by rw [h a b ha hb, h a' b' ha' hb']
theorem crossings_band (hk : 0 < k) (q κ : Nat) {D : BookDrawing m n k} {K : Circ m n} {x y : Nat → Nat} (hS : Sorted D K x y) :
    ((crossings (bandDrawing hk q κ D) : Nat) : Int) = crk K fun a b => blk k q (K.da a + b + κ) := by
  have hS' : Sorted (bandDrawing hk q κ D) K x y := ⟨hS.ha, hS.hb, hS.sa, hS.sb, hS.aa, hS.ab, hS.bb⟩
  rw [hS'.crossings]
  refine crk_congr K fun a b ha hb => ?_
  rw [pageN_eq _ (hS.ha a ha) (hS.hb b hb)]
  show blk k q (bBefore D (D.a ⟨x a, hS.ha a ha⟩) + bBefore D (D.b ⟨y b, hS.hb b hb⟩) + κ) = _
  rw [bBefore_a hS ha, bBefore_b hS hb]

theorem alternations_zero (h : m = 0 ∨ n = 0) (D : BookDrawing m n k) : alternations D = 0 := by
  rcases h with h | h
  · subst h; rfl
  · subst h
    have h1 : ((alternations D : Nat) : Int) = S m fun _ => S m fun _ => 0 := sumFin_S _ _ fun _ => sumFin_S _ _ fun _ => rfl
    rw [S_zero2 fun _ _ _ _ => rfl] at h1; omega
theorem crossings_zero (h : m = 0 ∨ n = 0) (D : BookDrawing m n k) : crossings D = 0 := by
  have h1 := crossings_S D
  have h2 : ((crossings D : Nat) : Int) = 0 := by
    rw [h1]
    rcases h with h | h
    · subst h; exact S_zero2 fun _ _ _ _ => by split <;> rfl
    · subst h; rfl
  omega
/-- the bounds for the number of crossings -/
theorem periodic_bounds (hk : 2 ≤ k) (D : BookDrawing (k * p) (k * q) k) (h : Periodic D) :
    3 * k * (p * (k * (p - 1)) * (q * (k * (q - 1))) : Int) + (k - 2) * (12 * alternations D - (k * k - 1) * ((p * (k * q)) * (p * (k * q)))) ≤ 12 * k * (crossings D : Int) ∧
    (Mirrored D → ∃ D' : BookDrawing (k * p) (k * q) k, D'.a = D.a ∧ D'.b = D.b ∧
      12 * k * (crossings D' : Int) = 3 * k * (p * (k * (p - 1)) * (q * (k * (q - 1))) : Int) + (k - 2) * (12 * alternations D - (k * k - 1) * ((p * (k * q)) * (p * (k * q))))) := by
  by_cases h0 : p = 0 ∨ q = 0
  · have h1 : k * p = 0 ∨ k * q = 0 := by
      rcases h0 with h0 | h0
      · exact Or.inl (by rw [h0, Nat.mul_zero])
      · exact Or.inr (by rw [h0, Nat.mul_zero])
    have h2 := crossings_zero h1 D
    rw [alternations_zero h1]
    have h5 : (p : Int) * q = 0 := by rcases h0 with h0 | h0 <;> subst h0 <;> simp
    have e1 : ((p : Int) * (k * q)) * (p * (k * q)) = 0 := by rw [show (p : Int) * (k * q) = p * q * k by grind, h5]; simp
    have e2 : (p : Int) * (k * (p - 1)) * (q * (k * (q - 1))) = 0 := by rw [show (p : Int) * (k * (p - 1)) * (q * (k * (q - 1))) = p * q * (k * (p - 1) * (k * (q - 1))) by grind, h5]; simp
    rw [e1, e2, h2]
    exact ⟨by simp, fun _ => ⟨D, rfl, rfl, by rw [h2]; simp⟩⟩
  · have hp : 0 < p := by omega
    have hq : 0 < q := by omega
    obtain ⟨K, x, y, hS⟩ := exists_sorted D (Nat.mul_pos (by omega) hp) (Nat.mul_pos (by omega) hq)
    have hR := periodic_rot hk hp h hS
    have h2 := rot_bound hk hp hq D hS hR
    have e : 12 * (alternations D : Int) - (k * k - 1) * ((p * (k * q)) * (p * (k * q))) = 6 * k * arcs K p q := by rw [alternations_rot hS hR]; omega
    refine ⟨?_, fun hM => ?_⟩
    · rw [e]
      have := Int.mul_le_mul_of_nonneg_left h2 (show (0 : Int) ≤ 3 * k by omega)
      grind
    · obtain ⟨u, v, w, hv, hw⟩ := mirrored_da hM hS
      have l1 : p ≤ k * p := Nat.le_mul_of_pos_left _ (by omega)
      have h4 := crk_rot (by omega) hq hR (w * (q - 1))
      rw [shifted_mirror hq hR (Nat.le_trans l1 hv) fun t ht => hw t (by omega)] at h4
      refine ⟨bandDrawing (by omega) q (w * (q - 1)) D, rfl, rfl, ?_⟩
      rw [crossings_band (by omega) q _ hS, e]
      generalize crk K (fun a b => blk k q (K.da a + b + w * (q - 1))) = c at *
      generalize arcs K p q = A at *
      have h5 : 3 * (k : Int) * (4 * c + 2 * k * A) = 3 * k * (p * (k * (p - 1)) * (q * (k * (q - 1))) + 4 * (k - 1) * A) := by rw [h4]
      grind
theorem periodicNumber_eq {t : Nat} (hk : 2 ≤ k) : periodicNumber (k * p) (k * q) k t = 3 * k * (p * (k * (p - 1)) * (q * (k * (q - 1))) : Int) + (k - 2) * (12 * t - (k * k - 1) * ((p * (k * q)) * (p * (k * q)))) := by
  have h1 : ∀ p : Nat, ((p * (k * p - k) : Nat) : Int) = p * (k * (p - 1)) := fun p => by
    rcases Nat.eq_zero_or_pos p with h | h
    · subst h; simp
    · obtain ⟨p, rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
      rw [show k * (p + 1) - k = k * p by rw [Nat.mul_succ]; omega]; push_cast; grind
  unfold periodicNumber
  rw [Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_cancel_left _ (by omega), Int.natCast_mul, h1, h1, Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.pow_succ, Int.pow_succ, Int.pow_zero]
  push_cast; grind
end BookCrossing.Order
