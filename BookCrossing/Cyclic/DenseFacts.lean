import BookCrossing.Cyclic.DenseAll
/-! Tests for the small facts about the data of a certificate, and functions that expand the data. -/
namespace BookCrossing.Cyclic
open BookCrossing BookCrossing.Check
/-- a test for all blocks of `T` bits of a number with `2 ^ k` blocks; the number is divided into halves -/
noncomputable def allH (T : Nat) (p : Nat → Nat → Bool) : Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun i X => force (Nat.mod X (Nat.pow 2 T)) fun Y => p i Y) (fun k ih i X =>
    and (force (DC.lowB (Nat.mul T (Nat.pow 2 k)) X) fun Y => ih i Y) (force (Nat.shiftRight X (Nat.mul T (Nat.pow 2 k))) fun Y => ih (Nat.add i (Nat.pow 2 k)) Y))
theorem allH_sound {T : Nat} {p : Nat → Nat → Bool} : ∀ {k i X : Nat}, allH T p k i X = true → ∀ j, j < 2 ^ k → p (i + j) (dgt T X j) = true
  | 0, i, X, h, j, hj => by
    have h : force (X % 2 ^ T) (fun Y => p i Y) = true := h
    rw [force_eq] at h
    have : j = 0 := by simpa using hj
    rw [this, dgt_eq, Nat.mul_zero, Nat.pow_zero, Nat.div_one]; exact h
  | k + 1, i, X, h, j, hj => by
    have h : (force (DC.lowB (T * 2 ^ k) X) (fun Y => allH T p k i Y) && force (X >>> (T * 2 ^ k)) (fun Y => allH T p k (i + 2 ^ k) Y)) = true := h
    rw [Bool.and_eq_true, force_eq, force_eq, DC.lowB_eq] at h
    rw [Nat.pow_succ] at hj
    by_cases c : j < 2 ^ k
    · have := allH_sound h.1 j c
      rwa [dgt_mod c] at this
    · have := allH_sound h.2 (j - 2 ^ k) (by omega)
      rwa [dgt_shr, show i + 2 ^ k + (j - 2 ^ k) = i + j by omega, show j - 2 ^ k + 2 ^ k = j by omega] at this
namespace DC
/-- `l` bits from position `s` on -/
noncomputable def subB (X s l : Nat) : Nat := lowB l (Nat.shiftRight X s)
/-- The values of the reflected function, with `v` bits for every element. The representatives are numbered such that the first `2 n` ones are pairs of page functions that are exchanged by the reflection, the next `a` ones do not change,
and for the last ones the reflection is a permutation of the blocks. Nothing has to be proved about this function. -/
noncomputable def rfN (v Q n a : Nat) (S : List Nat) (X : Nat) : Nat :=
  sumK 6 fun k => Nat.shiftLeft
    (Nat.add (subB X (Nat.mul v (Nat.add (Nat.mul k Q) n)) (Nat.mul v n)) (Nat.add (Nat.shiftLeft (subB X (Nat.mul v (Nat.mul k Q)) (Nat.mul v n)) (Nat.mul v n))
      (Nat.add (Nat.shiftLeft (subB X (Nat.mul v (Nat.add (Nat.mul k Q) (Nat.mul 2 n))) (Nat.mul v a)) (Nat.mul v (Nat.mul 2 n)))
        (Nat.shiftLeft (subB X (Nat.mul v (Nat.add (Nat.mul (S.getD k 0) Q) (Nat.add (Nat.mul 2 n) a))) (Nat.mul v (Nat.sub Q (Nat.add (Nat.mul 2 n) a)))) (Nat.mul v (Nat.add (Nat.mul 2 n) a))))))
    (Nat.mul (Nat.mul k Q) v)
/-- a table with 8 numbers of `v` bits for every element, expanded to 16 digits of `t` bits for every element -/
noncomputable def fA (v t X : Nat) : Nat := wide2 v t 3 12 (wide2 (Nat.mul 8 v) (Nat.mul 16 t) 11 0 X)
/-- the 8 numbers `a 0, …, a 7` of every element are replaced by `a 0, a 7, …, a 1` -/
noncomputable def rev8 (v N X : Nat) : Nat :=
  force (Nat.mul (Nat.sub (Nat.pow 2 v) 1) (oneN (Nat.mul 8 v) N)) fun m => Nat.add (Nat.land X m) (sumK 7 fun g => Nat.shiftLeft (Nat.land (Nat.shiftRight X (Nat.mul v (Nat.succ g))) m) (Nat.mul v (Nat.sub 7 g)))
/-- the table of the reflected function -/
noncomputable def fB (v t Q n a : Nat) (S : List Nat) (X : Nat) : Nat := fA v t (rev8 v (Nat.mul 6 Q) (rfN (Nat.mul 8 v) Q n a S X))

/-! ### Tests -/
/-- all digits of the function are small, and the digits `8, …, 15` of every element are 0 -/
noncomputable def valT (v t N X : Nat) : Bool := Nat.beq (Nat.land X (bc t (fun d => bif Nat.blt d 8 then Nat.sub (Nat.pow 2 v) 1 else 0) (oneN (Nat.mul t 16) N))) X
noncomputable def qT (w t N q : Nat) : Bool := allH (Nat.mul t 16) (fun j B => or (Nat.ble N j) (Nat.blt B (Nat.pow 2 w))) 11 0 q
/-- the six blocks of the numbers `q` are equal -/
noncomputable def qB (t Q q : Nat) : Bool := force (dgt (Nat.mul (Nat.mul t 16) Q) q 0) fun Y => allB (fun k => Nat.beq (dgt (Nat.mul (Nat.mul t 16) Q) q k) Y) 6
noncomputable def markT (t N cds : Nat) (ind : Nat → Nat → Nat) : Bool :=
  allB (fun i => allB (fun p => allH (Nat.mul t 16) (fun j B => or (Nat.ble N j) (Nat.beq B (bif Nat.beq (uncode (dgt 13 cds j) i) p then 1 else 0))) 11 0 (ind i p)) 3) 8
noncomputable def invT (N cds inv : Nat) : Bool := allB (fun j => Nat.beq (dgt 11 inv (dgt 13 cds j)) j) N
noncomputable def actT (Q cds : Nat) (m : List Nat) (b : Bool) : Bool :=
  allB (fun j => force (Nat.add (Nat.mul (m.getD (Nat.div j Q) 0) Q) (Nat.mod j Q)) fun k => and (Nat.blt k (Nat.mul 6 Q)) (Nat.beq (dgt 13 cds k) (code 8 fun i => act [b] (uncode (dgt 13 cds j) i)))) (Nat.mul 6 Q)
def blkT (mA mB : List Nat) : Bool := and (Nat.beq mA.length 6) (Nat.beq mB.length 6)
variable {C : DC}
theorem val_sound (hvt : 9 * 2 ^ C.v < 2 ^ C.t) {φ : Nat} (h : valT C.v C.t C.N φ = true) {j g : Nat} (hj : j < C.N) (hg : g < 16) :
    if g < 8 then dgt C.t φ (16 * j + g) < 2 ^ C.v else dgt C.t φ (16 * j + g) = 0 := by
  have pv : 0 < 2 ^ C.v := Nat.pow_pos (by decide)
  have e := Nat.eq_of_beq_eq_true h
  have e : φ &&& (bc C.t (fun d => bif Nat.blt d 8 then 2 ^ C.v - 1 else 0) (oneN (C.t * 16) C.N)) = φ := e
  have o16 : ∀ y, y < C.N → dgt C.t (oneN (C.t * 16) C.N) (16 * y) = 1 := fun y hy => by
    have := ones16 (C := C) hy (show 0 < 16 by decide)
    rwa [Nat.add_zero, ite_eq_left rfl] at this
  have h1 := dgt_bc (t := C.t) (X := oneN (C.t * 16) C.N) (N := C.N) (A := 2 ^ C.v) (fun j hj g h1 h2 => by rw [ones16 hj h2]; exact ite_eq_right (by omega)) (fun d => bif Nat.blt d 8 then 2 ^ C.v - 1 else 0) (fun d _ y hy => by
    rw [o16 y hy, Nat.mul_one]; cases Nat.blt d 8 <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega) hvt hj hg
  have h2 : dgt C.t φ (16 * j + g) ≤ dgt C.t (bc C.t (fun d => bif Nat.blt d 8 then 2 ^ C.v - 1 else 0) (oneN (C.t * 16) C.N)) (16 * j + g) := by
    have h3 := dgt_and C.t φ (bc C.t (fun d => bif Nat.blt d 8 then 2 ^ C.v - 1 else 0) (oneN (C.t * 16) C.N)) (16 * j + g)
    rw [e] at h3
    rw [h3]; exact Nat.and_le_right
  rw [h1, o16 j hj, Nat.mul_one] at h2
  by_cases c : g < 8
  · have c' : Nat.blt g 8 = true := Nat.ble_eq_true_of_le c
    rw [ite_eq_left (by omega), c'] at h2
    rw [ite_eq_left c]
    have h2 : dgt C.t φ (16 * j + g) ≤ 2 ^ C.v - 1 := h2
    omega
  · have c' : Nat.blt g 8 = false := by
      cases h4 : Nat.blt g 8 with
      | false => rfl
      | true => exact absurd (Nat.le_of_ble_eq_true h4) c
    rw [c'] at h2
    rw [ite_eq_right c]
    split at h2 <;> exact Nat.le_zero.mp h2
/-- digits of a small block -/
theorem blk_dgt {t X j B : Nat} (h : dgt (t * 16) X j = B) (hB : B < 2 ^ t) : dgt t X (16 * j) = B ∧ ∀ g, 0 < g → g < 16 → dgt t X (16 * j + g) = 0 := by
  have key : ∀ g, g < 16 → dgt t X (16 * j + g) = dgt t B g := fun g hg => by rw [← h, dgt_add_mul t X j g 16 hg, Nat.mul_comm 16 j]
  constructor
  · have := key 0 (by decide)
    rw [Nat.add_zero] at this
    rw [this, dgt_eq, Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt hB]
  · intro g h1 h2
    rw [key g h2, dgt_eq, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hB (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right t h1))), Nat.zero_mod]
theorem facts_of (hN : C.N ≤ 2 ^ 11) (q0 : 0 < C.Q) (v0 : 0 < C.v) (vt : C.v ≤ C.t) (hvt : 9 * 2 ^ C.v < 2 ^ C.t) (h9 : 9 < 2 ^ C.t) (hw : C.w ≤ C.t) (h1 : allL (valT C.v C.t C.N) C.fam = true) (h2 : qT C.w C.t C.N C.q = true) (h2' : qB C.t C.Q C.q = true)
    (h3 : markT C.t C.N C.cds C.ind = true) (h4 : invT C.N C.cds C.inv = true) (h5 : actT C.Q C.cds C.mA true = true) (h6 : actT C.Q C.cds C.mB false = true) (h7 : blkT C.mA C.mB = true)
    (h8 : ∀ e, e ∈ C.opt → e.g < 8 ∧ e.k < 6) (h10 : ∀ e, e ∈ C.opt → e.p < 3) : C.Facts where
  q0 := q0
  v0 := v0
  vt := vt
  values φ hφ j hj g hg := val_sound hvt (allL_sound h1 φ hφ) hj hg
  qs j hj := by
    have h := allH_sound h2 j (by omega)
    rw [Nat.zero_add, Bool.or_eq_true] at h
    have h := Nat.le_of_ble_eq_true (h.resolve_left fun h => by have := Nat.le_of_ble_eq_true h; omega)
    have h : dgt (C.t * 16) C.q j < 2 ^ C.w := h
    obtain ⟨k1, k2⟩ := blk_dgt rfl (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hw))
    exact ⟨by rw [k1]; exact h, k2⟩
  marks i hi p hp j hj := by
    have h := allH_sound (allB_sound (allB_sound h3 i hi) p hp) j (by omega)
    rw [Nat.zero_add, Bool.or_eq_true] at h
    have h := Nat.eq_of_beq_eq_true (h.resolve_left fun h => by have := Nat.le_of_ble_eq_true h; omega)
    have t1 : 1 < 2 ^ C.t := by omega
    have e : (bif Nat.beq (uncode (C.cdA j) i) p then 1 else 0) = if uncode (C.cdA j) i = p then 1 else 0 := by
      by_cases e : uncode (C.cdA j) i = p
      · rw [ite_eq_left e, e, Nat.beq_refl]; rfl
      · rw [ite_eq_right e]
        cases h10 : Nat.beq (uncode (C.cdA j) i) p with
        | true => exact absurd (Nat.eq_of_beq_eq_true h10) e
        | false => rfl
    have h : dgt (C.t * 16) (C.ind i p) j = (bif Nat.beq (uncode (C.cdA j) i) p then 1 else 0) := h
    rw [e] at h
    exact blk_dgt h (by split <;> omega)
  inv j hj := Nat.eq_of_beq_eq_true (allB_sound h4 j hj)
  act b j hj := by
    have hk : ∀ b, C.be b j < C.N ∧ C.cdA (C.be b j) = (code 8 fun i => act [b] (uncode (C.cdA j) i)) := fun b => by
      have h : actT C.Q C.cds (C.mb b) b = true := by cases b; exact h6; exact h5
      have h := allB_sound h j hj
      rw [force_eq, Bool.and_eq_true] at h
      exact ⟨Nat.le_of_ble_eq_true h.1, Nat.eq_of_beq_eq_true h.2⟩
    refine ⟨(hk b).1, (hk b).2, ?_⟩
    have hq : j / C.Q < 6 := by rw [Nat.div_lt_iff_lt_mul q0]; exact hj
    have hr : j % C.Q < C.Q := Nat.mod_lt _ q0
    have hm : (C.mb b).getD (j / C.Q) 0 < 6 := by
      have h := (hk b).1
      have h : (C.mb b).getD (j / C.Q) 0 * C.Q + j % C.Q < 6 * C.Q := h
      exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h)
    have e : ∀ k, k < 6 → dgt C.t C.q (16 * (k * C.Q + j % C.Q)) = dgt C.t (dgt (C.t * 16 * C.Q) C.q 0) (16 * (j % C.Q)) := fun k hk => by
      unfold qB at h2'
      rw [force_eq] at h2'
      have h : dgt (C.t * 16 * C.Q) C.q k = dgt (C.t * 16 * C.Q) C.q 0 := Nat.eq_of_beq_eq_true (allB_sound h2' k hk)
      rw [← h, Nat.mul_assoc C.t 16 C.Q, dgt_add_mul C.t C.q k _ (16 * C.Q) (by omega)]
      congr 1; rw [Nat.mul_add, Nat.mul_left_comm]
    have e1 : j = j / C.Q * C.Q + j % C.Q := by rw [Nat.mul_comm]; exact (Nat.div_add_mod j C.Q).symm
    have e2 := e (j / C.Q) hq
    rw [← e1] at e2
    rw [e2]; exact e _ hm
  blocks b := by
    unfold blkT at h7
    rw [Bool.and_eq_true] at h7
    cases b
    · exact Nat.eq_of_beq_eq_true h7.2
    · exact Nat.eq_of_beq_eq_true h7.1
  opt := h8
  part := h10
end DC
end BookCrossing.Cyclic
