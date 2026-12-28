import BookCrossing.Order.Bands
/-! # The number of crossings of the drawing -/
namespace BookCrossing.Order
open BookCrossing
variable {m n k p q : Nat}

theorem near_per (hq : 0 < q) (δ ω : Nat) : near k q δ (ω + k * q) = near k q δ ω := by
  unfold near
  refine S_ext (fun μ => S_ext (fun μ' => ?_) _) _
  have h1 : ∀ μ, blk k q (ω + k * q + μ) = blk k q (ω + μ) := fun μ => (congrArg (blk k q) (by omega)).trans (blk_per hq (ω + μ) 1)
  rw [h1, h1]
theorem near_shift (hk : 0 < k) (hq : 0 < q) (δ ω s : Nat) : near k q δ (ω + q * s) = near k q δ ω := by
  unfold near
  refine S_ext (fun μ => S_ext (fun μ' => ?_) _) _
  have h1 : ∀ μ, blk k q (ω + q * s + μ) = (s + blk k q (ω + μ)) % k := fun μ => by
    unfold blk
    rw [show ω + q * s + μ = ω + μ + q * s by omega, Nat.add_mul_div_left _ _ hq, Nat.add_mod_mod, Nat.add_comm]
  have h2 : blk k q (ω + q * s + μ) = blk k q (ω + q * s + μ') ↔ blk k q (ω + μ) = blk k q (ω + μ') := by
    rw [h1, h1]
    exact ⟨add_mod_inj (Nat.mod_lt _ hk) (Nat.mod_lt _ hk), fun h => by rw [h]⟩
  by_cases h : blk k q (ω + μ) = blk k q (ω + μ')
  · rw [ite_eq_left h, ite_eq_left (h2.2 h)]
  · rw [ite_eq_right h, ite_eq_right (mt h2.1 h)]

theorem crk_band (K : Circ m (k * q)) (hq : 0 < q) (κ : Nat) : crk K (fun a b => blk k q (K.da a + b + κ)) =
    S m fun a => S m (fun i => near k q (K.da (a + i) - K.da a) (K.da a + K.da (a + i) + κ)) - near k q 0 (K.da a + K.da a + κ) := by
  rw [crk_cy]
  apply S_congr; intro a ha
  have d1 : K.da a ≤ k * q := Circ.d_le (Nat.le_of_lt (K.pa_bound ha))
  obtain ⟨f, hf⟩ : ∃ f : Nat → Int, f = fun i => near k q (K.da (a + i) - K.da a) (K.da a + K.da (a + i) + κ) := ⟨_, rfl⟩
  have h1 : ∀ a', a' < m → (S (k * q) fun b => S (k * q) fun b' => if a ≠ a' ∧ blk k q (K.da a + b + κ) = blk k q (K.da a' + b' + κ) ∧ Cy K a b a' b' then 1 else 0)
      = (fun i => if i = 0 then 0 else f i) (cyc a m a') := fun a' ha' => by
    have d2 : K.da a' ≤ k * q := Circ.d_le (Nat.le_of_lt (K.pa_bound ha'))
    dsimp only
    by_cases h2 : a = a'
    · rw [ite_eq_left (by unfold cyc; split <;> omega)]
      exact S_zero2 fun b b' _ _ => ite_eq_right fun h3 => h3.1 h2
    · have e1 : ∀ y y' b, y' ≤ k * q → blk k q (y + b + κ) = blk k q (y + y' + κ + cyc y' (k * q) b) := fun y y' b _ => by
        unfold cyc
        split
        · congr 1; omega
        · exact (blk_per hq (y + b + κ) 1).symm.trans (congrArg (blk k q) (by omega))
      have h3 : (S (k * q) fun b => S (k * q) fun b' => if a ≠ a' ∧ blk k q (K.da a + b + κ) = blk k q (K.da a' + b' + κ) ∧ Cy K a b a' b' then 1 else 0) = near k q (gap K a a') (K.da a + K.da a' + κ) := by
        unfold near
        rw [← S_rot d2 fun μ => S (k * q) fun μ' => if blk k q (K.da a + K.da a' + κ + μ) = blk k q (K.da a + K.da a' + κ + μ') then (if μ + gap K a a' < μ' then 1 else 0) else 0]
        apply S_ext; intro b
        show _ = S (k * q) fun μ' => if blk k q (K.da a + K.da a' + κ + cyc (K.da a') (k * q) b) = blk k q (K.da a + K.da a' + κ + μ') then (if cyc (K.da a') (k * q) b + gap K a a' < μ' then 1 else 0) else 0
        rw [← S_rot d1 fun μ' => if blk k q (K.da a + K.da a' + κ + cyc (K.da a') (k * q) b) = blk k q (K.da a + K.da a' + κ + μ') then (if cyc (K.da a') (k * q) b + gap K a a' < μ' then 1 else 0) else 0]
        apply S_ext; intro b'
        show _ = if blk k q (K.da a + K.da a' + κ + cyc (K.da a') (k * q) b) = blk k q (K.da a + K.da a' + κ + cyc (K.da a) (k * q) b') then (if Cy K a b a' b' then 1 else 0) else 0
        rw [← e1 _ _ _ d2, show K.da a + K.da a' + κ = K.da a' + K.da a + κ by omega, ← e1 _ _ _ d1]
        by_cases h4 : blk k q (K.da a + b + κ) = blk k q (K.da a' + b' + κ)
        · rw [ite_eq_left h4]
          by_cases h5 : Cy K a b a' b'
          · rw [ite_eq_left h5, ite_eq_left ⟨h2, h4, h5⟩]
          · rw [ite_eq_right h5, ite_eq_right fun h6 => h5 h6.2.2]
        · rw [ite_eq_right h4, ite_eq_right fun h6 => h4 h6.2.1]
      rw [h3, hf]
      unfold gap cyc
      by_cases h4 : a ≤ a'
      · rw [ite_eq_left h4, ite_eq_left h4, ite_eq_right (by omega)]; dsimp only; rw [Nat.add_sub_cancel' h4]
      · rw [ite_eq_right h4, ite_eq_right h4, ite_eq_right (by omega)]; dsimp only; rw [Nat.add_sub_cancel' (by omega), K.da_per, show K.da a + (K.da a' + k * q) + κ = K.da a + K.da a' + κ + k * q by omega, near_per hq]
  rw [S_congr h1]
  refine (S_rot (Nat.le_of_lt ha) fun i => if i = 0 then 0 else f i).trans ?_
  have h4 : f 0 = near k q 0 (K.da a + K.da a + κ) := by rw [hf]; dsimp only; rw [Nat.add_zero, Nat.sub_self]
  rw [← h4, ← hf]
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [S_succ', S_succ', ite_eq_left rfl, S_ext (G := fun i => f (i + 1)) fun i => ite_eq_right (by omega)]; omega

/-- the sum that depends on the choice of `κ` -/
def shifted (K : Circ m n) (p q κ : Nat) : Int := S m fun a => S p fun r => psi q (K.da a + K.da (a + r) + κ)
theorem crk_rot {K : Circ (k * p) (k * q)} (hk : 0 < k) (hq : 0 < q) (h : Rot K p q) (κ : Nat) :
    4 * crk K (fun a b => blk k q (K.da a + b + κ)) + 2 * k * arcs K p q = p * (k * (p - 1)) * (q * (k * (q - 1))) + 4 * (k - 1) * shifted K p q κ := by
  -- the sum over all arcs from one a-vertex
  have h1 : ∀ a, 2 * (S (k * p) (fun i => near k q (K.da (a + i) - K.da a) (K.da a + K.da (a + i) + κ)) - near k q 0 (K.da a + K.da a + κ))
      = S p (fun r => k * ((q : Int) * (q - 1) - (q - 1) * (((K.da (a + r) : Nat) : Int) - K.da a) - (((K.da (a + r) : Nat) : Int) - K.da a) * (q - (((K.da (a + r) : Nat) : Int) - K.da a))) + 2 * (k - 1) * psi q (K.da a + K.da (a + r) + κ)) - k * (q * (q - 1)) := fun a => by
    have h2 := far_eq (q := q) (δ := 0) (by omega)
    rw [near_zero _ hk hq, S_mul_add, S_comm, Int.mul_sub, ← S_mul]
    congr 1
    · apply S_congr; intro r hr
      have h3 := h.arc_le a (Nat.le_of_lt hr)
      have h4 := far_eq (q := q) (δ := K.da (a + r) - K.da a) (by omega)
      rw [S_ext (G := fun s => near k q (K.da (a + r) - K.da a + q * s) (K.da a + K.da (a + r) + κ)) fun s => by
        rw [show a + (p * s + r) = a + r + p * s by omega, h.da_mul, show K.da (a + r) + q * s - K.da a = K.da (a + r) - K.da a + q * s by omega,
          show K.da a + (K.da (a + r) + q * s) + κ = K.da a + K.da (a + r) + κ + q * s by omega, near_shift hk hq], near_sum _ hk hq (by omega), Int.mul_add, Int.mul_left_comm 2, h4,
        show ((K.da (a + r) - K.da a : Nat) : Int) = ((K.da (a + r) : Nat) : Int) - K.da a by omega]
      grind
    · rw [Int.mul_left_comm, h2]; grind
  -- the number of b-vertices in all arcs
  have h5 : S (k * p) (fun a => S p fun r => ((K.da (a + r) : Nat) : Int) - K.da a) = (k * q : Nat) * S p fun r => (r : Int) := by
    rw [S_comm, ← S_mul]
    refine S_ext (fun i => ?_) p
    rw [S_sub, S_shift (fun a => ((K.da a : Nat) : Int)) (k * q : Nat) (fun a => by rw [K.da_per]; push_cast; rfl) i]
    grind
  have h6 : 2 * S p (fun r => (r : Int)) = p * (p - 1) := by
    have := S_up p
    rw [S_add, S_const] at this; grind
  rw [crk_band K hq κ, show (4 : Int) * S (k * p) (fun a => S (k * p) (fun i => near k q (K.da (a + i) - K.da a) (K.da a + K.da (a + i) + κ)) - near k q 0 (K.da a + K.da a + κ))
    = 2 * (2 * S (k * p) fun a => S (k * p) (fun i => near k q (K.da (a + i) - K.da a) (K.da a + K.da (a + i) + κ)) - near k q 0 (K.da a + K.da a + κ)) by omega, ← S_mul, S_ext h1]
  have h7 : ∀ a, S p (fun r => k * ((q : Int) * (q - 1) - (q - 1) * (((K.da (a + r) : Nat) : Int) - K.da a) - (((K.da (a + r) : Nat) : Int) - K.da a) * (q - (((K.da (a + r) : Nat) : Int) - K.da a))) + 2 * (k - 1) * psi q (K.da a + K.da (a + r) + κ)) - k * (q * (q - 1))
      = ((k * (p * ((q : Int) * (q - 1))) - k * (q * (q - 1))) - k * (q - 1) * (S p fun r => ((K.da (a + r) : Nat) : Int) - K.da a)) - k * S p (fun r => (((K.da (a + r) : Nat) : Int) - K.da a) * (q - (((K.da (a + r) : Nat) : Int) - K.da a)))
        + 2 * (k - 1) * S p fun r => psi q (K.da a + K.da (a + r) + κ) := fun a => by
    rw [S_add, S_mul, S_mul, S_sub, S_sub, S_const, S_mul]; grind
  rw [S_ext h7, S_add, S_mul, S_sub, S_mul, S_sub, S_mul, S_const, h5]
  unfold arcs shifted
  generalize S p (fun r => (r : Int)) = R at *
  generalize S (k * p) (fun a => S p fun r => (((K.da (a + r) : Nat) : Int) - K.da a) * (q - (((K.da (a + r) : Nat) : Int) - K.da a))) = A
  generalize S (k * p) (fun a => S p fun r => psi q (K.da a + K.da (a + r) + κ)) = B
  have h8 : (k : Int) * (q - 1) * (k * q * R) * 2 = k * (q - 1) * (k * q * (p * (p - 1))) := by rw [← h6]; grind
  push_cast
  grind
end BookCrossing.Order
