import BookCrossing.Order.Symmetric
/-! # The number of alternating sets of four vertices -/
namespace BookCrossing.Order
open BookCrossing
variable {m n k p q : Nat}

/-- four times the number of alternating sets, in terms of the positions on the circle -/
def alt (K : Circ m n) : Int := S m fun a => S m fun a' => S n fun b => S n fun b' => if Alternate (K.pa a) (K.pa a') (K.pb b) (K.pb b') then 1 else 0
theorem alternations_alt {D : BookDrawing m n k} {K : Circ m n} {x y : Nat → Nat} (h : Sorted D K x y) : 4 * ((alternations D : Nat) : Int) = alt K := by
  obtain ⟨F, hF⟩ : ∃ F : Nat → Nat → Nat → Nat → Int, F = fun i j p q => if Alternate (posA D i) (posA D j) (posB D p) (posB D q) then 1 else 0 := ⟨_, rfl⟩
  have h1 : ((alternations D : Nat) : Int) = S m fun i => S m fun j => if i < j then S n fun p => S n fun q => if p < q then F i j p q else 0 else 0 := by
    unfold alternations
    refine sumFin_S _ _ fun i => sumFin_S _ _ fun j => ?_
    have h2 : ((sumFin n fun p => sumFin n fun q => if i < j ∧ p < q ∧ Alternate (D.a i) (D.a j) (D.b p) (D.b q) then 1 else 0 : Nat) : Int) = S n fun p => S n fun q => if i.val < j.val ∧ p < q ∧ Alternate (posA D i) (posA D j) (posB D p) (posB D q) then 1 else 0 := by
      refine sumFin_S _ _ fun p => sumFin_S _ _ fun q => ?_
      rw [posA_eq D i.isLt, posA_eq D j.isLt, posB_eq D p.isLt, posB_eq D q.isLt]
      by_cases h3 : i < j ∧ p < q ∧ Alternate (D.a i) (D.a j) (D.b p) (D.b q)
      · rw [ite_eq_left h3]; exact (ite_eq_left (c := i.val < j.val ∧ p.val < q.val ∧ _) h3).symm
      · rw [ite_eq_right h3]; exact (ite_eq_right (c := i.val < j.val ∧ p.val < q.val ∧ _) h3).symm
    rw [h2, hF]
    by_cases h3 : i.val < j.val
    · rw [ite_eq_left h3]
      refine S_ext (fun p => S_ext (fun q => ?_) n) n
      by_cases h4 : p < q
      · rw [ite_eq_left h4]; simp only [h3, h4, true_and]
      · rw [ite_eq_right h4, ite_eq_right fun h5 => h4 h5.2.1]
    · rw [ite_eq_right h3]; exact S_zero2 fun p q _ _ => ite_eq_right fun h4 => h3 h4.1
  have s1 : ∀ i j p q, F i j p q = F i j q p := fun i j p q => by rw [hF]; dsimp only; unfold Alternate; split <;> split <;> omega
  have s2 : ∀ i j p q, F i j p q = F j i p q := fun i j p q => by rw [hF]; dsimp only; unfold Alternate; split <;> split <;> omega
  have h2 : ∀ i j, 2 * S n (fun p => S n fun q => if p < q then F i j p q else 0) = S n fun p => S n fun q => F i j p q := fun i j =>
    half_sum (F i j) n (fun p q _ _ => s1 i j p q) fun p _ => by rw [hF]; exact ite_eq_right (by unfold Alternate; omega)
  have h3 := half_sum (fun i j => 2 * S n fun p => S n fun q => if p < q then F i j p q else 0) m (fun i j _ _ => by rw [h2, h2]; exact S_ext (fun p => S_ext (fun q => s2 i j p q) n) n) fun i _ => by
    rw [h2]; exact S_zero2 fun p q _ _ => by rw [hF]; exact ite_eq_right (by unfold Alternate; omega)
  have h4 : 4 * ((alternations D : Nat) : Int) = S m fun i => S m fun j => S n fun p => S n fun q => F i j p q := by
    rw [h1, show ∀ z : Int, 4 * z = 2 * (2 * z) by omega, ← S_mul2, S_ext fun i => S_ext (fun j => show 2 * (if i < j then (S n fun p => S n fun q => if p < q then F i j p q else 0) else 0) = if i < j then 2 * (S n fun p => S n fun q => if p < q then F i j p q else 0) else 0 by split <;> omega) m, h3]
    exact S_ext (fun i => S_ext (fun j => h2 i j) m) m
  rw [h4, ← h.sa fun i => S m fun j => S n fun p => S n fun q => F i j p q]
  apply S_congr; intro a ha
  rw [← h.sa fun j => S n fun p => S n fun q => F (x a) j p q]
  apply S_congr; intro a' ha'
  rw [← h.sb fun p => S n fun q => F (x a) (x a') p q]
  apply S_congr; intro b hb
  rw [← h.sb fun q => F (x a) (x a') (y b) q]
  apply S_congr; intro b' hb'
  have e1 := h.ab a b ha hb
  have e2 := h.ab a' b ha' hb
  have e3 := h.ab a b' ha hb'
  have e4 := h.ab a' b' ha' hb'
  have e5 := h.aa a a' ha ha'
  have e6 := h.aa a' a ha' ha
  have k1 := K.pa_ne_pb a b
  have k2 := K.pa_ne_pb a' b
  have k3 := K.pa_ne_pb a b'
  have k4 := K.pa_ne_pb a' b'
  have n1 := posA_ne D (h.ha a ha) (h.hb b hb)
  have n2 := posA_ne D (h.ha a' ha') (h.hb b hb)
  have n3 := posA_ne D (h.ha a ha) (h.hb b' hb')
  have n4 := posA_ne D (h.ha a' ha') (h.hb b' hb')
  have e : Alternate (posA D (x a)) (posA D (x a')) (posB D (y b)) (posB D (y b')) ↔ Alternate (K.pa a) (K.pa a') (K.pb b) (K.pb b') := by unfold Alternate; omega
  rw [hF]; dsimp only
  by_cases h5 : Alternate (K.pa a) (K.pa a') (K.pb b) (K.pb b')
  · rw [ite_eq_left h5, ite_eq_left (e.2 h5)]
  · rw [ite_eq_right h5, ite_eq_right (mt e.1 h5)]
/-- The two parts can change their places. -/
theorem alt_swap (K : Circ m n) : alt K.swap = alt K := by
  unfold alt
  rw [S_swap4 (fun a a' b b' => if Alternate (K.pa a) (K.pa a') (K.pb b) (K.pb b') then 1 else 0)]
  refine S_ext (fun b => S_ext (fun b' => S_ext (fun a => S_ext (fun a' => ?_) m) m) n) n
  show (if Alternate (K.pb b) (K.pb b') (K.pa a) (K.pa a') then 1 else 0 : Int) = _
  have k1 := K.pa_ne_pb a b
  have k2 := K.pa_ne_pb a' b
  have k3 := K.pa_ne_pb a b'
  have k4 := K.pa_ne_pb a' b'
  unfold Alternate; split <;> split <;> omega
/-- the number of b-vertices between two a-vertices, times the number of the other b-vertices -/
theorem alt_eq (K : Circ m n) : alt K = 2 * S m fun a => S m fun i => (((K.da (a + i) : Nat) : Int) - K.da a) * (n - (((K.da (a + i) : Nat) : Int) - K.da a)) := by
  -- a pair of a-vertices
  have h1 : ∀ a a', a < m → a' < m → a ≤ a' → (S n fun b => S n fun b' => if Alternate (K.pa a) (K.pa a') (K.pb b) (K.pb b') then 1 else 0)
      = 2 * ((((K.da a' : Nat) : Int) - K.da a) * (n - (((K.da a' : Nat) : Int) - K.da a))) := fun a a' ha ha' h => by
    have l1 : ∀ b, K.pb b < K.pa a ↔ b < K.da a := fun b => K.pb_lt
    have l2 : ∀ b, K.pb b < K.pa a' ↔ b < K.da a' := fun b => K.pb_lt
    have d1 : K.da a' ≤ n := Circ.d_le (Nat.le_of_lt (K.pa_bound ha'))
    have h2 := K.da_mono h
    have h3 : ¬ K.pa a' < K.pa a := mt K.pa_mono.1 (by omega)
    rw [S_ext (G := fun b => (if K.da a ≤ b ∧ b < K.da a' then 1 else 0) * S n (fun b' => if b' < K.da a ∨ K.da a' ≤ b' then 1 else 0) + (if b < K.da a ∨ K.da a' ≤ b then 1 else 0) * S n fun b' => if K.da a ≤ b' ∧ b' < K.da a' then 1 else 0) fun b => by
      rw [← S_mul, ← S_mul, ← S_add]
      apply S_ext; intro b'
      have := l1 b; have := l2 b; have := l1 b'; have := l2 b'
      have := K.pa_ne_pb a b; have := K.pa_ne_pb a' b; have := K.pa_ne_pb a b'; have := K.pa_ne_pb a' b'
      have e : Alternate (K.pa a) (K.pa a') (K.pb b) (K.pb b') ↔ ((K.da a ≤ b ∧ b < K.da a') ∧ (b' < K.da a ∨ K.da a' ≤ b')) ∨ ((b < K.da a ∨ K.da a' ≤ b) ∧ K.da a ≤ b' ∧ b' < K.da a') := by unfold Alternate; omega
      by_cases h4 : Alternate (K.pa a) (K.pa a') (K.pb b) (K.pb b')
      · rw [ite_eq_left h4]
        have h5 := e.1 h4
        split <;> split <;> split <;> split <;> omega
      · rw [ite_eq_right h4]
        have h5 := mt e.2 h4
        split <;> split <;> split <;> split <;> omega, S_add, S_mul_right, S_mul_right, S_count, S_split h2 d1]
    rw [show ((min n (K.da a') - K.da a : Nat) : Int) = (K.da a' : Int) - K.da a by omega, show ((K.da a + n - K.da a' : Nat) : Int) = n - ((K.da a' : Int) - K.da a) by omega]
    grind
  have h2 : ∀ a a', (S n fun b => S n fun b' => if Alternate (K.pa a) (K.pa a') (K.pb b) (K.pb b') then 1 else 0) = S n fun b => S n fun b' => if Alternate (K.pa a') (K.pa a) (K.pb b) (K.pb b') then 1 else 0 := fun a a' =>
    S_ext (fun b => S_ext (fun b' => by unfold Alternate; split <;> split <;> omega) n) n
  unfold alt
  rw [← S_mul]
  apply S_congr; intro a ha
  rw [← S_rot (Nat.le_of_lt ha) fun i => (((K.da (a + i) : Nat) : Int) - K.da a) * (n - (((K.da (a + i) : Nat) : Int) - K.da a)), ← S_mul]
  apply S_congr; intro a' ha'
  by_cases h : a ≤ a'
  · rw [ite_eq_left h, Nat.add_sub_cancel' h]; exact h1 a a' ha ha' h
  · rw [ite_eq_right h, Nat.add_sub_cancel' (by omega), K.da_per, h2, h1 a' a ha' ha (by omega)]
    push_cast; grind
end BookCrossing.Order
