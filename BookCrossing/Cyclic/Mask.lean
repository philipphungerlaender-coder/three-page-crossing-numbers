import BookCrossing.Cyclic.FullBound
/-!
Rows of a certificate in which some entries are skipped. A skipped page function is marked: the highest bit of its digit is set in a second packed number.
This is used for certificates that hold only for a part of all types, and for lists of all types whose slack with a fixed type is small.
-/
namespace BookCrossing.Cyclic
open BookCrossing BookCrossing.Check
open BookCrossing.Num (W pack pack_smul pack_const ones Local okN)

namespace FC
variable (C : FC)

/-! ### Marks -/
/-- the highest bit of the digit `c` -/
def mark (X c : Nat) : Bool := Nat.testBit X (C.b * c + C.c)
variable {C}
theorem mark_lor (X Y c : Nat) : C.mark (Nat.lor X Y) c = (C.mark X c || C.mark Y c) := Nat.testBit_or X Y _
/-- the mark is the highest bit of the digit -/
theorem mark_dig (X : Nat) (f : Nat → Nat) (hf : ∀ i, i < C.m → f i < 3) : C.mark X (code C.m f) = Nat.testBit (dig C.b C.m X f) C.c := by
  rw [dig_eq C.b C.m X f hf, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, decide_eq_true (show C.c < C.b from Nat.lt_succ_self _), Bool.true_and, Nat.add_comm]; rfl
/-- if all highest bits are set, every page function is marked -/
theorem okN_mark {X : Nat} (h : okN C.top X = true) (f : Nat → Nat) (hf : ∀ i, i < C.m → f i < 3) : C.mark X (code C.m f) = true := by
  have h1 : X &&& C.top = C.top := Nat.eq_of_beq_eq_true h
  have hc : 2 ^ C.c < 2 ^ C.b := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
  have h2 : C.mark C.top (code C.m f) = true := by
    have e : C.top = pack C.b C.m fun _ => 2 ^ C.c := (pack_const C.b (2 ^ C.c) C.m).symm
    rw [mark_dig C.top f hf, e, dig_pack C.b C.m (fun _ => 2 ^ C.c) (fun _ _ _ => rfl) (fun _ => hc) f hf]
    exact Nat.testBit_two_pow_self
  have h3 : (C.mark X (code C.m f) && C.mark C.top (code C.m f)) = C.mark C.top (code C.m f) := by
    have := congrArg (fun Y => Nat.testBit Y (C.b * code C.m f + C.c)) h1
    simp only [Nat.testBit_and] at this; exact this
  rw [h2, Bool.and_true] at h3; exact h3
/-- a mark in the row of a certificate gives the inequality -/
theorem mark_yn (h : C.Cap) {s : Nat × Nat × Nat} (hs : s ∈ C.sup) {d : Nat} {f f' : Nat → Nat} (hf : ∀ i, i < C.m → f i < 3) (hf' : ∀ i, i < C.m → f' i < 3)
    (h1 : C.mark (C.yn s d (code C.m f)) (code C.m f') = true) : 2 ^ C.c ≤ C.yv s d f f' := by
  rw [mark_dig _ f' hf', yn_eq h hs d f hf, dig_pack C.b C.m _ (yv_local s d f) (yv_lt h hs d f) f' hf'] at h1
  exact Nat.ge_two_pow_of_testBit h1

/-! ### Slack -/
variable (C)
/-- slack of the inequality `s`; `t` is the value of the cluster term -/
def sl (s : Nat × Nat × Nat) (d : Nat) (f f' : Nat → Nat) (t : Int) : Int :=
  (s.1 : Int) * (C.M * (crel C.m d f f' : Int)) - ((s.1 : Int) * (s.2.2 + (C.P0 d f f' + C.mu * t)) + s.2.1 * (C.u * (C.qv f : Int) + C.u * (C.qv f' : Int)))
variable {C}
theorem yv_sl (h : C.Cap) {s : Nat × Nat × Nat} (hs : s ∈ C.sup) (d : Nat) (f f' : Nat → Nat) (t : Int) : (C.yv s d f f' : Int) = ((2 ^ C.c : Nat) : Int) + s.1 * (C.mu * t) + C.sl s d f f' t := by
  have h2 := qv_le h hs f f'
  have h3 : C.yv s d f f' + (s.1 * (C.J + s.2.2) + s.2.1 * C.u * C.qv f + s.2.1 * C.u * C.qv f') = s.1 * C.zv d f f' + 2 ^ C.c := by unfold yv; omega
  have h4 := congrArg (Nat.cast (R := Int)) h3
  simp only [Int.natCast_add, Int.natCast_mul] at h4
  rw [zv_int h] at h4
  unfold sl
  have e1 : (s.1 : Int) * (s.2.2 + (C.P0 d f f' + C.mu * t)) = s.1 * s.2.2 + (s.1 * C.P0 d f f' + s.1 * (C.mu * t)) := by rw [Int.mul_add, Int.mul_add]
  have e2 : (s.2.1 : Int) * (C.u * (C.qv f : Int) + C.u * (C.qv f' : Int)) = s.2.1 * C.u * C.qv f + s.2.1 * C.u * C.qv f' := by rw [Int.mul_add, Int.mul_assoc, Int.mul_assoc]
  have e3 : (s.1 : Int) * (C.M * (crel C.m d f f' : Int) - C.P0 d f f' + C.J) = s.1 * (C.M * (crel C.m d f f' : Int)) - s.1 * C.P0 d f f' + s.1 * C.J := by rw [Int.mul_add, Int.mul_sub]
  have e4 : (s.1 : Int) * ((C.J : Int) + s.2.2) = s.1 * C.J + s.1 * s.2.2 := Int.mul_add _ _ _
  rw [e3, e4] at h4
  rw [e1, e2]
  omega

/-! ### Tests -/
variable (C)
/-- the slack of the inequality `s` at the page function with the index `e` is at least `v`; `g` is the cluster term plus 1 -/
noncomputable def tV (s : Nat × Nat × Nat) (d c e v g : Nat) : Bool :=
  Nat.ble (Nat.add (Nat.add (Nat.pow 2 C.c) v) (Nat.mul (Nat.mul s.1 C.mu) g)) (Nat.add (C.ext C.b (C.yn s d c) e) (Nat.mul s.1 C.mu))
variable {C}
theorem tV_sound (h : C.Cap) {s : Nat × Nat × Nat} (hs : s ∈ C.sup) {d v g : Nat} {f f' : Nat → Nat} (hf : ∀ i, i < C.m → f i < 3) (hf' : ∀ i, i < C.m → f' i < 3)
    (h1 : C.tV s d (code C.m f) (code C.m f') v g = true) : (v : Int) ≤ C.sl s d f f' ((g : Int) - 1) := by
  have h2 : 2 ^ C.c + v + s.1 * C.mu * g ≤ C.ext C.b (C.yn s d (code C.m f)) (code C.m f') + s.1 * C.mu := Nat.le_of_ble_eq_true h1
  have hl := yv_lt h hs d f
  rw [ext_eq (Nat.le_refl _) _ f' hf', yn_eq h hs d f hf, dig_pack C.b C.m _ (yv_local s d f) hl f' hf', Nat.mod_eq_of_lt (show C.yv s d f f' < 2 ^ C.b from hl f')] at h2
  have h3 := Int.ofNat_le.mpr h2
  simp only [Int.natCast_add, Int.natCast_mul] at h3
  rw [yv_sl h hs d f f' ((g : Int) - 1)] at h3
  have e : (s.1 : Int) * (C.mu * ((g : Int) - 1)) = s.1 * C.mu * g - s.1 * C.mu := by rw [Int.mul_sub, Int.mul_sub, Int.mul_one, ← Int.mul_assoc]
  rw [e] at h3
  omega

/-! ### Permutations of the pages -/
theorem P0_act (d : Nat) : ∀ (w : List Bool) (f f' : Nat → Nat), C.P0 d (fun i => act w (f i)) (fun i => act w (f' i)) = C.P0 d f f'
  | [], _, _ => rfl
  | true :: w, f, f' => (P0_act d w (fun i => swA (f i)) fun i => swA (f' i)).trans (P0_swA d f f')
  | false :: w, f, f' => (P0_act d w (fun i => swB (f i)) fun i => swB (f' i)).trans (P0_swB d f f')
theorem qv_act (h : C.Cap) (h1 : Nat.beq (swp C.b C.m 1 C.qp) C.qp = true) (h2 : Nat.beq (swp C.b C.m 2 C.qp) C.qp = true) :
    ∀ (w : List Bool) (f : Nat → Nat), (∀ i, i < C.m → f i < 3) → C.qv (fun i => act w (f i)) = C.qv f
  | [], _, _ => rfl
  | true :: w, f, hf => by
    have e : C.qv (fun i => swA (f i)) = C.qv f := by simp only [swA_tr]; exact qv_tr h (by decide) (by decide) h1 f hf
    exact (qv_act h h1 h2 w (fun i => swA (f i)) fun i hi => swA_lt (hf i hi)).trans e
  | false :: w, f, hf => by
    have e : C.qv (fun i => swB (f i)) = C.qv f := by
      simp only [swB_tr]
      have a1 : ∀ i, i < C.m → tr 1 (f i) < 3 := fun i hi => tr_lt (by decide) (hf i hi)
      have a2 : ∀ i, i < C.m → tr 2 (tr 1 (f i)) < 3 := fun i hi => tr_lt (by decide) (a1 i hi)
      rw [qv_tr h (by decide) (by decide) h1 (fun i => tr 2 (tr 1 (f i))) a2, qv_tr h (by decide) (by decide) h2 (fun i => tr 1 (f i)) a1, qv_tr h (by decide) (by decide) h1 f hf]
    exact (qv_act h h1 h2 w (fun i => swB (f i)) fun i hi => swB_lt (hf i hi)).trans e
/-- The set of the marked page functions does not change if pages are exchanged. The test moves all digits at once. -/
noncomputable def closedM (C : FC) (X : Nat) : Bool :=
  force (Nat.land X (C.low C.b)) fun Y => and (Nat.beq (swp C.b C.m 1 Y) Y) (Nat.beq (swp C.b C.m 2 Y) Y)
theorem mark_tr {X : Nat} (h : closedM C X = true) (f : Nat → Nat) (hf : ∀ i, i < C.m → f i < 3) :
    C.mark X (code C.m fun i => tr 1 (f i)) = C.mark X (code C.m f) ∧ C.mark X (code C.m fun i => tr 2 (f i)) = C.mark X (code C.m f) := by
  unfold closedM at h
  rw [force_eq, Bool.and_eq_true] at h
  have hl : Local C.m fun f => dig C.b C.m X f % 2 ^ C.b := fun f f' e => by
    show dig C.b C.m X f % 2 ^ C.b = dig C.b C.m X f' % 2 ^ C.b
    rw [dig_congr C.b C.m X f f' e]
  have hF : ∀ f, dig C.b C.m X f % 2 ^ C.b < 2 ^ C.b := fun f => Nat.mod_lt _ (Nat.pow_pos (by decide))
  have hY : Nat.land X (C.low C.b) = pack C.b C.m fun f => dig C.b C.m X f % 2 ^ C.b := land_dig (Nat.le_refl _) C.m X
  have key : ∀ q, 0 < q → q < 3 → Nat.beq (swp C.b C.m q (Nat.land X (C.low C.b))) (Nat.land X (C.low C.b)) = true → C.mark X (code C.m fun i => tr q (f i)) = C.mark X (code C.m f) := fun q hq hq3 h1 => by
    have h1 := Nat.eq_of_beq_eq_true h1
    rw [hY, swp_eq C.b hq hq3 _ hl hF] at h1
    have h2 := dig_pack C.b C.m _ (local_tr q hl) (fun f => hF _) f hf
    rw [h1, dig_pack C.b C.m _ hl hF f hf] at h2
    have h3 : ∀ y, Nat.testBit y C.c = Nat.testBit (y % 2 ^ C.b) C.c := fun y => by
      rw [Nat.testBit_mod_two_pow, decide_eq_true (show C.c < C.b from Nat.lt_succ_self _), Bool.true_and]
    rw [mark_dig X _ (fun i hi => tr_lt hq3 (hf i hi)), mark_dig X f hf, h3, h3 (dig C.b C.m X f), h2]
  exact ⟨key 1 (by decide) (by decide) h.1, key 2 (by decide) (by decide) h.2⟩
theorem mark_act {X : Nat} (h : closedM C X = true) : ∀ (w : List Bool) (f : Nat → Nat), (∀ i, i < C.m → f i < 3) → C.mark X (code C.m fun i => act w (f i)) = C.mark X (code C.m f)
  | [], _, _ => rfl
  | true :: w, f, hf => by
    have e : C.mark X (code C.m fun i => swA (f i)) = C.mark X (code C.m f) := by simp only [swA_tr]; exact (mark_tr h f hf).1
    exact (mark_act h w (fun i => swA (f i)) fun i hi => swA_lt (hf i hi)).trans e
  | false :: w, f, hf => by
    have e : C.mark X (code C.m fun i => swB (f i)) = C.mark X (code C.m f) := by
      simp only [swB_tr]
      have a1 : ∀ i, i < C.m → tr 1 (f i) < 3 := fun i hi => tr_lt (by decide) (hf i hi)
      have a2 : ∀ i, i < C.m → tr 2 (tr 1 (f i)) < 3 := fun i hi => tr_lt (by decide) (a1 i hi)
      rw [(mark_tr h (fun i => tr 2 (tr 1 (f i))) a2).1, (mark_tr h (fun i => tr 1 (f i)) a1).2, (mark_tr h f hf).1]
    exact (mark_act h w (fun i => swB (f i)) fun i hi => swB_lt (hf i hi)).trans e
end FC
end BookCrossing.Cyclic
