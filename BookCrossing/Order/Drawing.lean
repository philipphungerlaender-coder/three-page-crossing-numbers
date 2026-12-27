import BookCrossing.Order.Sorted
/-! # The lower bound for drawings -/
namespace BookCrossing.Order
open BookCrossing
variable {m n k : Nat}

/-- the number of a-vertices among the first `t` vertices -/
def cnt (w : Nat → Nat × Bool × Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => cnt w t + if (w t).2.1 then 1 else 0
theorem cnt_eq (w : Nat → Nat × Bool × Nat) : ∀ t, ((cnt w t : Nat) : Int) = S t fun s => if (w s).2.1 then 1 else 0
  | 0 => rfl
  | t + 1 => by rw [cnt, S_succ, ← cnt_eq w t]; split <;> simp
theorem succ_mod_div {L t : Nat} (hL : 0 < L) : (t % L + 1 = L ∧ (t + 1) % L = 0 ∧ (t + 1) / L = t / L + 1) ∨ (t % L + 1 < L ∧ (t + 1) % L = t % L + 1 ∧ (t + 1) / L = t / L) := by
  have h1 := Nat.div_add_mod t L
  have h2 := Nat.mod_lt t hL
  by_cases h : t % L + 1 = L
  · left
    have h3 : t + 1 = L * (t / L + 1) := by rw [Nat.mul_succ]; omega
    exact ⟨h, by rw [h3]; exact Nat.mul_mod_right _ _, by rw [h3]; exact Nat.mul_div_cancel_left _ hL⟩
  · right
    have h3 : t + 1 = t % L + 1 + L * (t / L) := by omega
    exact ⟨by omega, by rw [h3, Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt (by omega), by rw [h3, Nat.add_mul_div_left _ _ hL, Nat.div_eq_of_lt (by omega)]; omega⟩

theorem exists_sorted (D : BookDrawing m n k) (hm : 0 < m) (hn : 0 < n) : ∃ (K : Circ m n) (α β : Nat → Nat), Sorted D K α β := by
  obtain ⟨w, hsum, hlt, hw⟩ := sorted_verts D
  have hL : 0 < m + n := by omega
  have cL : cnt w (m + n) = m := by
    have h1 := cnt_eq w (m + n)
    rw [hsum fun x => if x.2.1 then 1 else 0] at h1
    simp only [ite_true, S_const, Bool.false_eq_true, ite_false] at h1
    omega
  obtain ⟨K, hK⟩ := Circ.of_count hm hn (fun t => m * (t / (m + n)) + cnt w (t % (m + n))) (by simp [cnt]) (fun t => by
      rcases succ_mod_div (t := t) hL with ⟨h1, h2, h3⟩ | ⟨_, h2, h3⟩
      · rw [h2, h3, Nat.mul_succ]
        have h4 : cnt w (t % (m + n) + 1) = m := by rw [h1, cL]
        have h5 : cnt w 0 = 0 := rfl
        rw [cnt] at h4
        split at h4 <;> omega
      · rw [h2, h3, cnt]; split <;> omega)
    (fun t => by rw [Nat.add_mod_right, Nat.add_div_right _ hL, Nat.mul_succ]; omega)
  have hc : ∀ t, t ≤ m + n → K.c t = cnt w t := fun t ht => by
    rw [hK]; dsimp only
    by_cases h : t = m + n
    · subst h; rw [Nat.div_self hL, Nat.mod_self, cL]; simp [cnt]
    · rw [Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; simp
  -- the kind of a vertex
  have fa : ∀ a, a < m → (w (K.pa a)).2.2 < m ∧ w (K.pa a) = (posA D (w (K.pa a)).2.2, true, (w (K.pa a)).2.2) := fun a ha => by
    have h1 := K.pa_bound ha
    have h2 := K.c_pa a
    rw [hc _ (by omega), hc _ (by omega), cnt] at h2
    rcases hw _ h1 with ⟨i, hi, e⟩ | ⟨p, hp, e⟩
    · rw [e]; exact ⟨hi, rfl⟩
    · rw [e] at h2; simp at h2; omega
  have fb : ∀ b, b < n → (w (K.pb b)).2.2 < n ∧ w (K.pb b) = (posB D (w (K.pb b)).2.2, false, (w (K.pb b)).2.2) := fun b hb => by
    have h1 := K.pb_bound hb
    have h2 := K.d_pb b
    have h3 := K.tot (K.pb b)
    have h4 := K.tot (K.pb b + 1)
    rw [hc _ (by omega)] at h3 h4
    rw [cnt] at h4
    rcases hw _ h1 with ⟨i, hi, e⟩ | ⟨p, hp, e⟩
    · rw [e] at h4; simp at h4; omega
    · rw [e]; exact ⟨hp, rfl⟩
  -- sums over all vertices
  have walk : ∀ F : Nat × Bool × Nat → Int, ∀ t, t ≤ m + n → S t (fun s => F (w s)) = S (cnt w t) (fun a => F (w (K.pa a))) + S (t - cnt w t) fun b => F (w (K.pb b)) := by
    intro F t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      have h1 := K.tot t
      have h2 := K.tot (t + 1)
      have h3 := hc t (by omega)
      have h4 := hc (t + 1) ht
      rw [S_succ, ih (by omega)]
      rw [h3] at h1
      rw [h4] at h2
      rcases K.step t with h5 | h5
      · rw [show cnt w (t + 1) = cnt w t + 1 by omega, S_succ, show t + 1 - (cnt w t + 1) = t - cnt w t by omega, ← h3, h5.2]; omega
      · rw [show cnt w (t + 1) = cnt w t by omega, show t + 1 - cnt w t = t - cnt w t + 1 by omega, S_succ, show t - cnt w t = K.d t by omega, h5.2]; omega
  have total : ∀ F : Nat × Bool × Nat → Int, S m (fun a => F (w (K.pa a))) + S n (fun b => F (w (K.pb b))) = S m (fun i => F (posA D i, true, i)) + S n fun p => F (posB D p, false, p) := fun F => by
    have h1 := walk F (m + n) (Nat.le_refl _)
    rw [cL, Nat.add_sub_cancel_left, hsum] at h1
    exact h1.symm
  have lt_iff : ∀ s t, s < m + n → t < m + n → (s < t ↔ (w s).1 < (w t).1) := fun s t hs ht => ⟨fun h => hlt s t h ht, fun h => by
    rcases Nat.lt_trichotomy s t with h1 | h1 | h1
    · exact h1
    · subst h1; omega
    · have := hlt t s h1 hs; omega⟩
  refine ⟨K, fun a => (w (K.pa a)).2.2, fun b => (w (K.pb b)).2.2, fun a ha => (fa a ha).1, fun b hb => (fb b hb).1, fun F => ?_, fun F => ?_, fun a a' ha ha' => ?_, fun a b ha hb => ?_, fun b b' hb hb' => ?_⟩
  · have h1 := total fun x => if x.2.1 then F x.2.2 else 0
    simp only [ite_true, Bool.false_eq_true, ite_false, S_zero, Int.add_zero] at h1
    rw [S_congr (G := fun a => F (w (K.pa a)).2.2) fun a ha => by rw [(fa a ha).2]; simp, S_eq_zero (n := n) fun b hb => by rw [(fb b hb).2]; simp] at h1
    simpa using h1
  · have h1 := total fun x => if x.2.1 then 0 else F x.2.2
    simp only [ite_true, Bool.false_eq_true, ite_false, S_zero, Int.zero_add] at h1
    rw [S_congr (n := n) (G := fun b => F (w (K.pb b)).2.2) fun b hb => by rw [(fb b hb).2]; simp, S_eq_zero (n := m) fun a ha => by rw [(fa a ha).2]; simp] at h1
    simpa using h1
  · rw [lt_iff _ _ (K.pa_bound ha) (K.pa_bound ha'), (fa a ha).2, (fa a' ha').2]
  · rw [lt_iff _ _ (K.pa_bound ha) (K.pb_bound hb), (fa a ha).2, (fb b hb).2]
  · rw [lt_iff _ _ (K.pb_bound hb) (K.pb_bound hb'), (fb b hb).2, (fb b' hb').2]

/-! ### The number of crossings -/
theorem sumFin_S : ∀ {n : Nat} (F : Fin n → Nat) (G : Nat → Int), (∀ i : Fin n, ((F i : Nat) : Int) = G i.val) → ((sumFin n F : Nat) : Int) = S n G
  | 0, _, _, _ => rfl
  | n + 1, F, G, h => by
    rw [OnePage.sumFin_last, S_succ, Int.natCast_add, sumFin_S (fun i => F i.castSucc) G fun i => h i.castSucc, h (Fin.last n)]; rfl
theorem half_sum (G : Nat → Nat → Int) (n : Nat) (hs : ∀ p q, p < n → q < n → G p q = G q p) (h0 : ∀ p, p < n → G p p = 0) :
    2 * S n (fun p => S n fun q => if p < q then G p q else 0) = S n fun p => S n fun q => G p q := by
  have h1 : S n (fun p => S n fun q => if p < q then G p q else 0) = S n fun p => S n fun q => if q < p then G p q else 0 := by
    rw [S_comm]
    exact S_congr fun q hq => S_congr fun p hp => by rw [hs p q hp hq]
  have h2 : S n (fun p => S n fun q => G p q) = S n (fun p => S n fun q => if p < q then G p q else 0) + S n fun p => S n fun q => if q < p then G p q else 0 := by
    rw [← S_add2]
    apply S_congr; intro p hp
    apply S_congr; intro q hq
    rcases Nat.lt_trichotomy p q with h | h | h
    · rw [ite_eq_left h, ite_eq_right (by omega)]; omega
    · subst h; rw [h0 p hp]; simp
    · rw [ite_eq_right (c := p < q) (by omega), ite_eq_left h]; omega
  omega
/-- `1` if the two edges cross -/
def crX (D : BookDrawing m n k) (i p j q : Nat) : Int := if pageN D i p = pageN D j q ∧ Alternate (posA D i) (posB D p) (posA D j) (posB D q) then 1 else 0
theorem crossings_S (D : BookDrawing m n k) : ((crossings D : Nat) : Int) = S n fun p => S n fun q => if p < q then S m fun i => S m fun j => crX D i p j q else 0 := by
  unfold crossings
  refine sumFin_S _ _ fun p => sumFin_S _ _ fun q => ?_
  by_cases h : p < q
  · rw [ite_eq_left h, ite_eq_left (c := p.val < q.val) h]
    refine sumFin_S _ _ fun i => sumFin_S _ _ fun j => ?_
    unfold crX
    rw [pageN_eq D i.isLt p.isLt, pageN_eq D j.isLt q.isLt, posA_eq D i.isLt, posA_eq D j.isLt, posB_eq D p.isLt, posB_eq D q.isLt]
    by_cases h1 : D.page i p = D.page j q ∧ Alternate (D.a i) (D.b p) (D.a j) (D.b q)
    · rw [ite_eq_left h1, ite_eq_left ⟨congrArg Fin.val h1.1, h1.2⟩]; rfl
    · rw [ite_eq_right h1, ite_eq_right fun h2 => h1 ⟨Fin.ext h2.1, h2.2⟩]; rfl
  · rw [ite_eq_right h, ite_eq_right (c := p.val < q.val) h]; rfl
theorem Sorted.cross {D : BookDrawing m n k} {K : Circ m n} {α β : Nat → Nat} (h : Sorted D K α β) {a b a' b' : Nat} (ha : a < m) (hb : b < n) (ha' : a' < m) (hb' : b' < n) (hne : b ≠ b') :
    Alternate (posA D (α a)) (posB D (β b)) (posA D (α a')) (posB D (β b')) ↔ a ≠ a' ∧ K.J a b a' b' ≠ 0 := by
  have hne1 : ∀ i p, i < m → p < n → posA D i ≠ posB D p := fun i p hi hp => by rw [posA_eq D hi, posB_eq D hp]; exact D.ab _ _
  have n1 := hne1 _ _ (h.ha a ha) (h.hb b hb)
  have n2 := hne1 _ _ (h.ha a ha) (h.hb b' hb')
  have n3 := hne1 _ _ (h.ha a' ha') (h.hb b hb)
  have n4 := hne1 _ _ (h.ha a' ha') (h.hb b' hb')
  have e1 := h.aa a a' ha ha'
  have e2 := h.aa a' a ha' ha
  have e3 := h.ab a b ha hb
  have e4 := h.ab a b' ha hb'
  have e5 := h.ab a' b ha' hb
  have e6 := h.ab a' b' ha' hb'
  have e7 := h.bb b b' hb hb'
  have e8 := h.bb b' b hb' hb
  have k1 := K.pa_ne_pb a b
  have k2 := K.pa_ne_pb a b'
  have k3 := K.pa_ne_pb a' b
  have k4 := K.pa_ne_pb a' b'
  have k5 : K.pb b ≠ K.pb b' := fun e => hne (by have := K.d_pb b; have := K.d_pb b'; rw [e] at *; omega)
  have h1 : Alternate (posA D (α a)) (posB D (β b)) (posA D (α a')) (posB D (β b')) ↔ Alternate (K.pa a) (K.pb b) (K.pa a') (K.pb b') := by
    unfold Alternate; omega
  rw [h1]
  by_cases e : a = a'
  · subst e
    unfold Alternate; omega
  · have k6 : K.pa a ≠ K.pa a' := fun e' => e (by have := K.c_pa a; have := K.c_pa a'; rw [e'] at *; omega)
    unfold Alternate Circ.J tt
    constructor
    · intro h2
      refine ⟨e, ?_⟩
      split <;> split <;> split <;> split <;> omega
    · rintro ⟨_, h2⟩
      refine Classical.byContradiction fun h3 => h2 ?_
      split <;> split <;> split <;> split <;> omega
theorem posA_ne (D : BookDrawing m n k) {i p : Nat} (hi : i < m) (hp : p < n) : posA D i ≠ posB D p := by rw [posA_eq D hi, posB_eq D hp]; exact D.ab _ _
theorem crX_symm (D : BookDrawing m n k) (p q : Nat) (hp : p < n) (hq : q < n) : S m (fun i => S m fun j => crX D i p j q) = S m fun i => S m fun j => crX D i q j p := by
  rw [S_comm]
  apply S_congr; intro j hj
  apply S_congr; intro i hi
  unfold crX
  have h1 := posA_ne D hi hp
  have h2 := posA_ne D hj hq
  have h3 := posA_ne D hi hq
  have h4 := posA_ne D hj hp
  by_cases e : p = q
  · subst e
    rw [ite_eq_right fun h5 => by have := h5.2; unfold Alternate at this; omega, ite_eq_right fun h5 => by have := h5.2; unfold Alternate at this; omega]
  · have h5 : posB D p ≠ posB D q := fun h6 => e (by rw [posB_eq D hp, posB_eq D hq] at h6; exact congrArg Fin.val (D.b_inj _ _ h6))
    have h6 := OnePage.alternate_symm h1 h2 h3 h4 h5
    by_cases h7 : pageN D i p = pageN D j q ∧ Alternate (posA D i) (posB D p) (posA D j) (posB D q)
    · rw [ite_eq_left h7, ite_eq_left ⟨h7.1.symm, h6.1 h7.2⟩]
    · rw [ite_eq_right h7, ite_eq_right fun h8 => h7 ⟨h8.1.symm, h6.2 h8.2⟩]
theorem crX_diag (D : BookDrawing m n k) (p : Nat) (hp : p < n) : S m (fun i => S m fun j => crX D i p j p) = 0 := by
  refine S_zero2 fun i j hi hj => ?_
  have h1 := posA_ne D hi hp
  exact ite_eq_right fun h5 => by have := h5.2; unfold Alternate at this; omega
/-- twice the number of crossings as a sum over all ordered pairs of edges -/
theorem two_crossings (D : BookDrawing m n k) : 2 * ((crossings D : Nat) : Int) = S n fun p => S n fun q => S m fun i => S m fun j => crX D i p j q := by
  rw [crossings_S]; exact half_sum (fun p q => S m fun i => S m fun j => crX D i p j q) n (crX_symm D) (crX_diag D)
theorem Sorted.crossings {D : BookDrawing m n k} {K : Circ m n} {α β : Nat → Nat} (h : Sorted D K α β) : ((crossings D : Nat) : Int) = crk K fun a b => pageN D (α a) (β b) := by
  have h1 := two_crossings D
  have h2 := half_sum (fun p q => S m fun i => S m fun j => crX D i (β p) j (β q)) n (fun p q hp hq => crX_symm D _ _ (h.hb p hp) (h.hb q hq)) fun p hp => crX_diag D _ (h.hb p hp)
  have h3 : S n (fun p => S n fun q => S m fun i => S m fun j => crX D i (β p) j (β q)) = S n fun p => S n fun q => S m fun i => S m fun j => crX D i p j q := by
    rw [h.sb fun p => S n fun q => S m fun i => S m fun j => crX D i p j (β q)]
    exact S_ext (fun p => h.sb fun q => S m fun i => S m fun j => crX D i p j q) n
  have h4 : ((BookCrossing.crossings D : Nat) : Int) = S n fun p => S n fun q => if p < q then S m fun i => S m fun j => crX D i (β p) j (β q) else 0 := by omega
  rw [h4]
  unfold crk
  apply S_congr; intro b hb
  apply S_congr; intro b' hb'
  by_cases h5 : b < b'
  · rw [ite_eq_left h5, ← h.sa fun i => S m fun j => crX D i (β b) j (β b')]
    apply S_congr; intro a ha
    rw [← h.sa fun j => crX D (α a) (β b) j (β b')]
    apply S_congr; intro a' ha'
    unfold crX
    have h6 := h.cross ha hb ha' hb' (by omega)
    by_cases h7 : pageN D (α a) (β b) = pageN D (α a') (β b') ∧ Alternate (posA D (α a)) (posB D (β b)) (posA D (α a')) (posB D (β b'))
    · rw [ite_eq_left h7, ite_eq_left ⟨h5, h7.1, h6.1 h7.2⟩]
    · rw [ite_eq_right h7, ite_eq_right fun h8 => h7 ⟨h8.2.1, h6.2 h8.2.2⟩]
  · rw [ite_eq_right h5]
    symm
    exact S_zero2 fun a a' _ _ => ite_eq_right fun h6 => h5 h6.1

/-- **The lower bound for all drawings.** -/
theorem drawing_bound (D : BookDrawing m n k) {p d : Nat} (hp : p < m) (hn : d + 1 < n) {K : Circ m n} {α β : Nat → Nat} (h : Sorted D K α β) :
    2 * (p * (d + 1)) * (m * n) + k * Phi K p d ≤ 2 * (crossings D : Int) + k * (p * (d + 1) * (m * (d + 2) + (n - (d + 2)) * (p + 1))) + 2 * Phi K p d := by
  rw [h.crossings]
  exact k_pages K hp hn k _ fun a b ha hb => by rw [pageN_eq D (h.ha a ha) (h.hb b hb)]; exact (D.page _ _).isLt
end BookCrossing.Order
