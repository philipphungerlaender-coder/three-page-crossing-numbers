import BookCrossing.Order.Rotation
import BookCrossing.Order.Rotate
/-! # The order of the vertices with the smallest number of alternating sets -/
namespace BookCrossing.Order
open BookCrossing
variable {m n k p q : Nat}

/-- If the sum over all arcs vanishes, then `p` consecutive a-vertices and `q` consecutive b-vertices follow each other in turn. -/
theorem arcs_zero {K : Circ m n} (h : Rot K p q) (hm : 0 < m) (hq : 0 < q) (h0 : arcs K p q = 0) :
    ∃ r, r < p ∧ ∀ e j, j < p → K.da (r + 1 + (p * e + j)) = K.da (r + 1) + q * e := by
  have h1 : ∀ r, r < p → K.da r = K.da 0 ∨ K.da r = K.da 0 + q := fun r hr => by
    have h2 : ∀ a, a < m → ∀ r, r < p → 0 ≤ (((K.da (a + r) : Nat) : Int) - K.da a) * (q - (((K.da (a + r) : Nat) : Int) - K.da a)) := fun a _ r hr => by
      have := h.arc_le a (Nat.le_of_lt hr); exact Int.mul_nonneg (by omega) (by omega)
    have h3 := S_nonneg_zero (fun r hr => h2 0 hm r hr) (S_nonneg_zero (fun a ha => S_nonneg fun r hr => h2 a ha r hr) h0 0 hm) r hr
    rw [Nat.zero_add] at h3
    rcases Int.mul_eq_zero.1 h3 with h4 | h4 <;> omega
  have hp' := h.da 0
  rw [Nat.zero_add] at hp'
  have h2 : ∀ l, l ≤ p → (∃ r, r < l ∧ K.da r = K.da 0 ∧ K.da (r + 1) = K.da 0 + q) ∨ K.da l = K.da 0 := fun l => by
    induction l with
    | zero => exact fun _ => Or.inr rfl
    | succ l ih =>
      intro hl
      rcases ih (by omega) with ⟨r, h3, h4⟩ | h3
      · exact Or.inl ⟨r, by omega, h4⟩
      · by_cases h4 : l + 1 = p
        · exact Or.inl ⟨l, by omega, h3, by rw [h4]; exact hp'⟩
        · rcases h1 (l + 1) (by omega) with h5 | h5
          · exact Or.inr h5
          · exact Or.inl ⟨l, by omega, h3, h5⟩
  rcases h2 p (Nat.le_refl _) with ⟨r, h3, h4, h5⟩ | h3
  · refine ⟨r, h3, fun e j hj => ?_⟩
    have h6 := K.da_mono (show r + 1 ≤ r + 1 + j by omega)
    have h7 := K.da_mono (show r + 1 + j ≤ r + p by omega)
    rw [h.da] at h7
    rw [show r + 1 + (p * e + j) = r + 1 + j + p * e by omega, h.da_mul]; omega
  · omega

theorem before_gap (K : Circ m n) {r a b : Nat} (hr : r < m) (ha : a < m) (hb : b < n) : Before (K.pa r) (K.pa a) (K.pb b) ↔ gap K r a ≤ cyc (K.da r) n b := by
  have d1 : K.da r ≤ n := Circ.d_le (Nat.le_of_lt (K.pa_bound hr))
  have d2 : K.da a ≤ n := Circ.d_le (Nat.le_of_lt (K.pa_bound ha))
  have l1 : K.pb b < K.pa a ↔ b < K.da a := K.pb_lt
  have l2 : K.pb b < K.pa r ↔ b < K.da r := K.pb_lt
  have m1 : K.pa a < K.pa r ↔ a < r := K.pa_mono
  have k1 := K.pa_ne_pb a b
  have k2 := K.pa_ne_pb r b
  have m5 := K.da_mono (a := a) (a' := r)
  have m6 := K.da_mono (a := r) (a' := a)
  unfold Before gap cyc
  split <;> split <;> omega
/-- the sizes of the classes -/
theorem S_class {c r : Nat} (hc : c < k) (hp : 0 < p) (hr : r ≤ k * p) : S (k * p) (fun a => if cyc r (k * p) a / p = c then 1 else 0) = p := by
  refine (S_rot hr fun s => if s / p = c then 1 else 0).trans ?_
  rw [S_mul_add, S_single_eq hc fun e _ hne => S_eq_zero fun j hj => ite_eq_right (by rw [Nat.mul_add_div hp, Nat.div_eq_of_lt hj]; omega),
    S_congr (G := fun _ => 1) fun j hj => ite_eq_left (by rw [Nat.mul_add_div hp, Nat.div_eq_of_lt hj]; omega), S_const, Int.mul_one]
theorem classOrder_of_arcs (hk : 2 ≤ k) (hp : 0 < p) (hq : 0 < q) {D : BookDrawing (k * p) (k * q) k} {K : Circ (k * p) (k * q)} {x y : Nat → Nat} (hS : Sorted D K x y) (h : Rot K p q) (h0 : arcs K p q = 0) :
    ∃ (α : Fin (k * p) → Fin k) (β : Fin (k * q) → Fin k), ClassOrder D α β ∧ (∀ c, classSize α c = p) ∧ ∀ c, classSize β c = q := by
  have l1 : 2 * p ≤ k * p := Nat.mul_le_mul_right p hk
  obtain ⟨r', hr', hK⟩ := arcs_zero h (by omega) hq h0
  obtain ⟨r, hr⟩ : ∃ r, r = r' + 1 := ⟨_, rfl⟩
  rw [← hr] at hK
  have lr : r < k * p := by omega
  have d1 : K.da r ≤ k * q := Circ.d_le (Nat.le_of_lt (K.pa_bound lr))
  have cl : ∀ {r m a : Nat}, r ≤ m → a < m → cyc r m a < m := fun h1 h2 => by unfold cyc; split <;> omega
  obtain ⟨A, hA⟩ : ∃ A : Fin (k * p) → Nat, A = fun i => sumFin (k * p) fun l => if Before (D.a ⟨x r, hS.ha r lr⟩) (D.a l) (D.a i) then 1 else 0 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Fin (k * q) → Nat, B = fun i => sumFin (k * q) fun l => if Before (D.a ⟨x r, hS.ha r lr⟩) (D.b l) (D.b i) then 1 else 0 := ⟨_, rfl⟩
  have eA : ∀ a (ha : a < k * p), A ⟨x a, hS.ha a ha⟩ = cyc r (k * p) a := fun a ha => by rw [hA]; exact arc_a hS lr ha
  have eB : ∀ b (hb : b < k * q), B ⟨y b, hS.hb b hb⟩ = cyc (K.da r) (k * q) b := fun b hb => by rw [hB]; exact arc_ab hS lr hb
  have sA : ∀ i : Fin (k * p), ∃ a, ∃ ha : a < k * p, i = ⟨x a, hS.ha a ha⟩ := fun i => by
    obtain ⟨a, ha, e⟩ := hS.surjA i.isLt; exact ⟨a, ha, Fin.ext e.symm⟩
  have sB : ∀ i : Fin (k * q), ∃ b, ∃ hb : b < k * q, i = ⟨y b, hS.hb b hb⟩ := fun i => by
    obtain ⟨b, hb, e⟩ := hS.surjB i.isLt; exact ⟨b, hb, Fin.ext e.symm⟩
  have bA : ∀ i, A i / p < k := fun i => by
    obtain ⟨a, ha, rfl⟩ := sA i
    rw [eA a ha]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm p k]; exact cl (Nat.le_of_lt lr) ha)
  have bB : ∀ i, B i / q < k := fun i => by
    obtain ⟨b, hb, rfl⟩ := sB i
    rw [eB b hb]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm q k]; exact cl d1 hb)
  refine ⟨fun i => ⟨A i / p, bA i⟩, fun i => ⟨B i / q, bB i⟩, ⟨D.a ⟨x r, hS.ha r lr⟩, fun i j => ?_⟩, fun c => ?_, fun c => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := sA i
    obtain ⟨b, hb, rfl⟩ := sB j
    show _ ↔ A ⟨x a, hS.ha a ha⟩ / p ≤ B ⟨y b, hS.hb b hb⟩ / q
    have h1 := hS.aa a r ha lr
    have h2 := hS.ab a b ha hb
    have h3 := hS.ab r b lr hb
    rw [posA_eq D (hS.ha a ha), posA_eq D (hS.ha r lr)] at h1
    rw [posA_eq D (hS.ha a ha), posB_eq D (hS.hb b hb)] at h2
    rw [posA_eq D (hS.ha r lr), posB_eq D (hS.hb b hb)] at h3
    have n1 := D.ab ⟨x a, hS.ha a ha⟩ ⟨y b, hS.hb b hb⟩
    have n2 := D.ab ⟨x r, hS.ha r lr⟩ ⟨y b, hS.hb b hb⟩
    have n3 := K.pa_ne_pb a b
    have n4 := K.pa_ne_pb r b
    have e : Before (D.a ⟨x r, hS.ha r lr⟩) (D.a ⟨x a, hS.ha a ha⟩) (D.b ⟨y b, hS.hb b hb⟩) ↔ Before (K.pa r) (K.pa a) (K.pb b) := by unfold Before; omega
    rw [e, before_gap K lr ha hb, eA a ha, eB b hb, gap_cyc K lr]
    have h4 := Nat.div_add_mod (cyc r (k * p) a) p
    have h5 := hK (cyc r (k * p) a / p) _ (Nat.mod_lt (cyc r (k * p) a) hp)
    rw [h4] at h5
    rw [h5, Nat.add_sub_cancel_left, Nat.le_div_iff_mul_le hq, Nat.mul_comm]
  · have h1 : ((classSize (fun i => (⟨A i / p, bA i⟩ : Fin k)) c : Nat) : Int) = S (k * p) fun a => if cyc r (k * p) a / p = c.val then 1 else 0 := by
      rw [show c = ⟨c.val, c.isLt⟩ from rfl, classSize_S _ c.isLt, ← hS.sa]
      apply S_congr; intro a ha
      rw [cls_eq _ (hS.ha a ha)]
      show (if A ⟨x a, hS.ha a ha⟩ / p = c.val then 1 else 0 : Int) = _
      rw [eA a ha]
    rw [S_class c.isLt hp (Nat.le_of_lt lr)] at h1; omega
  · have h1 : ((classSize (fun i => (⟨B i / q, bB i⟩ : Fin k)) c : Nat) : Int) = S (k * q) fun b => if cyc (K.da r) (k * q) b / q = c.val then 1 else 0 := by
      rw [show c = ⟨c.val, c.isLt⟩ from rfl, classSize_S _ c.isLt, ← hS.sb]
      apply S_congr; intro b hb
      rw [cls_eq _ (hS.hb b hb)]
      show (if B ⟨y b, hS.hb b hb⟩ / q = c.val then 1 else 0 : Int) = _
      rw [eB b hb]
    rw [S_class c.isLt hq d1] at h1; omega

/-! ### The number of alternating sets for the order in the drawing of de Klerk, Pasechnik and Salazar -/
theorem steps_eq {A : Nat → Nat} (h0 : A 0 = 0) (hk : A k = k * p) (h : ∀ e, e < k → A e + p ≤ A (e + 1)) {e : Nat} (he : e ≤ k) : A e = p * e := by
  have h1 : ∀ e i, e + i ≤ k → A e + p * i ≤ A (e + i) := fun e i => by
    induction i with
    | zero => exact fun _ => Nat.le_refl _
    | succ i ih => exact fun h2 => by have := ih (by omega); have := h (e + i) (by omega); rw [Nat.mul_succ, ← Nat.add_assoc e i 1]; omega
  have h2 := h1 0 e (by omega)
  have h3 := h1 e (k - e) (by omega)
  rw [Nat.zero_add, h0] at h2
  rw [Nat.add_sub_cancel' he, hk, Nat.mul_sub, Nat.mul_comm k p] at h3
  have := Nat.mul_le_mul_left p he
  omega
theorem arcs_of_classes (hk : 2 ≤ k) (hp : 0 < p) (hq : 0 < q) {D : BookDrawing (k * p) (k * q) k} {K : Circ (k * p) (k * q)} {x y : Nat → Nat} (hS : Sorted D K x y) (α : Fin (k * p) → Fin k) (β : Fin (k * q) → Fin k)
    (h : ∀ i j, D.a i < D.b j ↔ α i ≤ β j) (hα : ∀ c, classSize α c = p) (hβ : ∀ c, classSize β c = q) : Rot K p q ∧ arcs K p q = 0 := by
  obtain ⟨d, rfl⟩ : ∃ d, q = d + 1 := ⟨q - 1, by omega⟩
  obtain ⟨A, B, hB⟩ := exists_blocks hS α β h hp (fun c => Nat.le_of_eq (hα c).symm) (fun c => Nat.le_of_eq (hβ c).symm)
  have h1 : ∀ a, K.da a = (d + 1) * (a / p) := fun a => by
    induction a using Nat.strongRecOn with
    | ind a ih =>
      by_cases h2 : a < k * p
      · have h3 := Nat.div_add_mod a p
        have h4 := Nat.mod_lt a hp
        have h5 : a / p < k := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h2)
        have h6 := hB.dA (a / p) a h5 (by rw [steps_eq hB.A0 hB.Ak hB.hA (Nat.le_of_lt h5)]; omega) (by rw [steps_eq hB.A0 hB.Ak hB.hA h5, Nat.mul_succ]; omega)
        exact h6.trans (steps_eq hB.B0 hB.Bk hB.hB (Nat.le_of_lt h5))
      · have h3 := K.da_per (a - k * p)
        have h4 : 0 < k * p := Nat.mul_pos (by omega) hp
        have h6 := ih (a - k * p) (by omega)
        have h7 : a - k * p + k * p = a := by omega
        rw [h7, h6] at h3
        have h5 : a / p = (a - k * p) / p + k := by
          rw [← Nat.add_mul_div_left _ _ hp, Nat.mul_comm p k, h7]
        rw [h3, h5, Nat.mul_add (d + 1) ((a - k * p) / p) k, Nat.mul_comm (d + 1) k]
  refine ⟨Rot.of_da K (Nat.mul_pos (by omega) hp) fun a _ => by rw [h1, h1, Nat.add_div_right _ hp, Nat.mul_succ], S_zero2 fun a r _ hr => ?_⟩
  have h2 : (a + r) / p = a / p ∨ (a + r) / p = a / p + 1 := by
    have h3 := Nat.div_le_div_right (c := p) (show a ≤ a + r by omega)
    have h4 := Nat.div_le_div_right (c := p) (show a + r ≤ a + p by omega)
    rw [Nat.add_div_right _ hp] at h4; omega
  rw [h1, h1]
  rcases h2 with h2 | h2
  · rw [h2, Int.sub_self, Int.zero_mul]
  · rw [h2, Nat.mul_succ, show (((d + 1) * (a / p) + (d + 1) : Nat) : Int) - ((d + 1) * (a / p) : Nat) = (d + 1 : Nat) by omega, Int.sub_self, Int.mul_zero]
end BookCrossing.Order
