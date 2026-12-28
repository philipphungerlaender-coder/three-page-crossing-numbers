import BookCrossing.Cyclic.Sym
import BookCrossing.Cyclic.FullAll
/-!
Tests for the rows of a certificate for all types (`FC`) that are used for a set of page functions. The inequality `s` may have a larger constant for the types outside of the set.
The set is given by marks: some page functions are marked in a packed number, and the test skips them.
-/
namespace BookCrossing.Cyclic
open BookCrossing BookCrossing.Check
open BookCrossing.Num (pack pack_const ones okN)

namespace FC
variable (C : FC)

/-! ### Tests for rows -/
/-- `yn` for a known row `z` -/
noncomputable def yz (s : Nat × Nat × Nat) (z c : Nat) : Nat :=
  Nat.sub (Nat.add (Nat.mul s.1 z) (Nat.mul (Nat.sub (Nat.pow 2 C.c) (Nat.add (Nat.mul s.1 (Nat.add C.J s.2.2)) (Nat.mul (Nat.mul s.2.1 C.u) (C.ext C.w C.qt c)))) (ones C.b C.m)))
    (Nat.mul (Nat.mul s.2.1 C.u) C.qp)
/-- the page function `c` belongs to a cluster -/
def isO (c : Nat) : Bool := C.opt.any fun j => Nat.beq j.c c
/-- the slack with the page function `e` is at least `v` -/
noncomputable def t1 (s : Nat × Nat × Nat) (d y c v e : Nat) : Bool :=
  Nat.ble (Nat.add (Nat.add (Nat.pow 2 C.c) v) (Nat.mul (Nat.mul s.1 C.mu) (sgn C.opt C.m d c e))) (Nat.add (C.ext C.b y e) (Nat.mul s.1 C.mu))
/-- all page functions that are not marked in `X` satisfy the inequality `s`; `z` is the row of the page function `c` -/
noncomputable def tS (s : Nat × Nat × Nat) (X d z c : Nat) : Bool :=
  force (C.yz s z c) fun y => bif C.isO c then and (okN C.top (Nat.lor y (Nat.lor X C.mo))) (C.opt.all fun e => or (C.mark X e.c) (C.t1 s d y c 0 e.c)) else okN C.top (Nat.lor y X)
variable {C}
theorem isO_get {c : Nat} (h : C.isO c = false) : get C.opt c = none := by
  cases h1 : get C.opt c with
  | none => rfl
  | some e =>
    obtain ⟨h2, h3⟩ := get_some h1
    have : C.isO c = true := List.any_eq_true.mpr ⟨e, h2, by rw [h3]; exact Nat.beq_refl c⟩
    rw [this] at h; exact absurd h (by decide)
theorem mark_mo (hm : C.moT = true) {f : Nat → Nat} (hf : ∀ i, i < C.m → f i < 3) (h : C.mark C.mo (code C.m f) = true) : ∃ e, e ∈ C.opt ∧ e.c = code C.m f := by
  have h1 := allC_sound C.b _ C.m 0 _ hm f hf
  rw [Nat.zero_add, Bool.or_eq_true] at h1
  rcases h1 with h1 | h1
  · rw [mark_dig _ f hf] at h
    have h2 := Nat.ge_two_pow_of_testBit h
    have h3 : dig C.b C.m C.mo f < 2 ^ C.c := Nat.le_of_ble_eq_true h1
    omega
  · rw [List.any_eq_true] at h1
    obtain ⟨e, h2, h3⟩ := h1
    exact ⟨e, h2, Nat.eq_of_beq_eq_true h3⟩
theorem t1_sound (h : C.Cap) {s : Nat × Nat × Nat} (hs : s ∈ C.sup) {d e v : Nat} {f f' : Nat → Nat} (hf : ∀ i, i < C.m → f i < 3) (hf' : ∀ i, i < C.m → f' i < 3)
    (h1 : C.t1 s e (C.yn s d (code C.m f)) (code C.m f) v (code C.m f') = true) : (v : Int) ≤ C.sl s d f f' ((sgn C.opt C.m e (code C.m f) (code C.m f') : Int) - 1) :=
  tV_sound h hs hf hf' h1
theorem tS_sound (h : C.Facts) {s : Nat × Nat × Nat} (hs : s ∈ C.sup) {X d e : Nat} {f f' : Nat → Nat} (hf : ∀ i, i < C.m → f i < 3) (hf' : ∀ i, i < C.m → f' i < 3)
    (h1 : C.tS s X e (C.zr d (code C.m f)) (code C.m f) = true) : C.mark X (code C.m f') = true ∨ 0 ≤ C.sl s d f f' ((sgn C.opt C.m e (code C.m f) (code C.m f') : Int) - 1) := by
  unfold tS at h1
  rw [force_eq] at h1
  have h1 : (bif C.isO (code C.m f) then and (okN C.top (Nat.lor (C.yn s d (code C.m f)) (Nat.lor X C.mo))) (C.opt.all fun e' => or (C.mark X e'.c) (C.t1 s e (C.yn s d (code C.m f)) (code C.m f) 0 e'.c))
    else okN C.top (Nat.lor (C.yn s d (code C.m f)) X)) = true := h1
  have fin : C.mark (C.yn s d (code C.m f)) (code C.m f') = true → sgn C.opt C.m e (code C.m f) (code C.m f') = 1 → 0 ≤ C.sl s d f f' ((sgn C.opt C.m e (code C.m f) (code C.m f') : Int) - 1) := by
    intro h2 h3
    have h4 := Int.ofNat_le.mpr (mark_yn h.cap hs hf hf' h2)
    rw [yv_sl h.cap hs d f f' 0] at h4
    simp only [Int.mul_zero, Int.add_zero] at h4
    rw [h3]; show 0 ≤ C.sl s d f f' 0
    omega
  cases ho : C.isO (code C.m f) with
  | false =>
    rw [ho] at h1
    have h2 := okN_mark (X := Nat.lor (C.yn s d (code C.m f)) X) h1 f' hf'
    rw [mark_lor, Bool.or_eq_true] at h2
    rcases h2 with h2 | h2
    · right; exact fin h2 (by unfold sgn; rw [isO_get ho])
    · exact .inl h2
  | true =>
    rw [ho] at h1
    have h1 : (okN C.top (Nat.lor (C.yn s d (code C.m f)) (Nat.lor X C.mo)) && C.opt.all fun e' => C.mark X e'.c || C.t1 s e (C.yn s d (code C.m f)) (code C.m f) 0 e'.c) = true := h1
    rw [Bool.and_eq_true] at h1
    cases h3 : get C.opt (code C.m f') with
    | some e' =>
      obtain ⟨h4, h5⟩ := get_some h3
      have h6 := List.all_eq_true.mp h1.2 e' h4
      rw [h5, Bool.or_eq_true] at h6
      rcases h6 with h6 | h6
      · exact .inl h6
      · right; have := t1_sound h.cap hs hf hf' h6; simpa using this
    | none =>
      have h2 := okN_mark h1.1 f' hf'
      rw [mark_lor, mark_lor, Bool.or_eq_true, Bool.or_eq_true] at h2
      rcases h2 with h2 | h2 | h2
      · right; exact fin h2 (by unfold sgn; rw [h3]; cases get C.opt (code C.m f) <;> rfl)
      · exact .inl h2
      · obtain ⟨e', h4, h5⟩ := mark_mo h.mask hf' h2
        obtain ⟨e2, h6⟩ := get_of_mem (List.mem_map.mpr ⟨e', h4, h5⟩)
        rw [h3] at h6; exact absurd h6 (by simp)

/-! ### Slacks for different constants -/
theorem Sl_lam (a e l l' : Nat) (x y : Ty C.m) : Sl C (a, e, l) x y = Sl C (a, e, l') x y + a * ((l' : Int) - l) := by
  unfold Sl
  simp only [Int.mul_add, Int.mul_sub]; omega
end FC
end BookCrossing.Cyclic
