import BookCrossing.Cyclic.Rows
/-! Soundness of the computed rows. -/
namespace BookCrossing.Cyclic
open BookCrossing BookCrossing.Check
open BookCrossing.Num (W W_pos upd pack ones pack_add pack_smul pack_ones pack_const pack_congr okN okN_one Local K sumN sumN_congr sumN_add sumN_zero sumN_comm sumN_le sumN_const pack_sumN)

variable {b m : Nat}
/-! ### The digits of a row -/
theorem key_S (f f' : Nat → Nat) : ∀ L : List It, (∀ t, t ∈ L → Good b m t) →
    (2 * ((tt b m L (part f' 0) : Int) - dU b m L (part f 0) (part f' 0)) + (dU b m L (part f 0) (part f' 1) + dU b m L (part f 0) (part f' 2)))
      + ((2 * ((tt b m L (part f' 1) : Int) - dU b m L (part f 1) (part f' 1)) + (dU b m L (part f 1) (part f' 0) + dU b m L (part f 1) (part f' 2)))
      + ((2 * ((tt b m L (part f' 2) : Int) - dU b m L (part f 2) (part f' 2)) + (dU b m L (part f 2) (part f' 0) + dU b m L (part f 2) (part f' 1)))
      + (((sumG (fun t => 4 * t.o * t.e * (2 * t.o - fld b m t.Y (part f' 0))) L : Nat) : Int) + (((sumG (fun t => 4 * t.o * t.e * (2 * t.o - fld b m t.Y (part f' 1))) L : Nat) : Int)
        + ((sumG (fun t => 4 * t.o * t.e * (2 * t.o - fld b m t.Y (part f' 2))) L : Nat) : Int)))))
      = 24 * (ws L : Int) - lsum (formS b m f f') L
  | [], _ => rfl
  | t :: L, h => by
    have ih := key_S f f' L fun a ha => h a (by simp [ha])
    have g := h t (by simp)
    have k0 := g.lY (part f' 0); have k1 := g.lY (part f' 1); have k2 := g.lY (part f' 2)
    have w : ws (t :: L) = t.e * (t.o * t.o) + ws L := rfl
    have y0 : ((2 * t.o - fld b m t.Y (part f' 0) : Nat) : Int) = 2 * t.o - fld b m t.Y (part f' 0) := by omega
    have y1 : ((2 * t.o - fld b m t.Y (part f' 1) : Nat) : Int) = 2 * t.o - fld b m t.Y (part f' 1) := by omega
    have y2 : ((2 * t.o - fld b m t.Y (part f' 2) : Nat) : Int) = 2 * t.o - fld b m t.Y (part f' 2) := by omega
    rw [w]
    simp only [tt, dU, sumG, lsum, formS, vS, tv, Int.natCast_add, Int.natCast_mul] at ih ⊢
    rw [y0, y1, y2]
    simp only [Int.cast_ofNat_Int] at ih ⊢
    generalize (fld b m t.X (part f 0) : Int) = a0
    generalize (fld b m t.X (part f 1) : Int) = a1
    generalize (fld b m t.X (part f 2) : Int) = a2
    generalize (fld b m t.Y (part f' 0) : Int) = b0
    generalize (fld b m t.Y (part f' 1) : Int) = b1
    generalize (fld b m t.Y (part f' 2) : Int) = b2
    generalize (t.o : Int) = o
    generalize (t.e : Int) = e
    grind
theorem key_T (f f' : Nat → Nat) : ∀ L : List It, (∀ t, t ∈ L → Good b m t) →
    ((dW b m L (part f 0) (part f' 0) : Int) + (dW b m L (part f 0) (part f' 1) + dW b m L (part f 0) (part f' 2)))
      + (((dW b m L (part f 1) (part f' 1) : Int) + (dW b m L (part f 1) (part f' 0) + dW b m L (part f 1) (part f' 2)))
      + (((dW b m L (part f 2) (part f' 2) : Int) + (dW b m L (part f 2) (part f' 0) + dW b m L (part f 2) (part f' 1)))
      + (((sumG (fun t => 3 * t.o * t.e * fld b m t.Y (part f' 0)) L : Nat) : Int) + (((sumG (fun t => 3 * t.o * t.e * fld b m t.Y (part f' 1)) L : Nat) : Int)
        + ((sumG (fun t => 3 * t.o * t.e * fld b m t.Y (part f' 2)) L : Nat) : Int)))))
      = 27 * (ws L : Int) - lsum (formT b m f f') L
  | [], _ => rfl
  | t :: L, h => by
    have ih := key_T f f' L fun a ha => h a (by simp [ha])
    have g := h t (by simp)
    have k0 := g.lY (part f' 0); have k1 := g.lY (part f' 1); have k2 := g.lY (part f' 2)
    have l0 := g.lX (part f 0); have l1 := g.lX (part f 1); have l2 := g.lX (part f 2)
    have w : ws (t :: L) = t.e * (t.o * t.o) + ws L := rfl
    have y0 : ((2 * t.o - fld b m t.Y (part f' 0) : Nat) : Int) = 2 * t.o - fld b m t.Y (part f' 0) := by omega
    have y1 : ((2 * t.o - fld b m t.Y (part f' 1) : Nat) : Int) = 2 * t.o - fld b m t.Y (part f' 1) := by omega
    have y2 : ((2 * t.o - fld b m t.Y (part f' 2) : Nat) : Int) = 2 * t.o - fld b m t.Y (part f' 2) := by omega
    have x0 : ((2 * t.o - fld b m t.X (part f 0) : Nat) : Int) = 2 * t.o - fld b m t.X (part f 0) := by omega
    have x1 : ((2 * t.o - fld b m t.X (part f 1) : Nat) : Int) = 2 * t.o - fld b m t.X (part f 1) := by omega
    have x2 : ((2 * t.o - fld b m t.X (part f 2) : Nat) : Int) = 2 * t.o - fld b m t.X (part f 2) := by omega
    rw [w]
    simp only [dW, kp, sumG, lsum, formT, vT, tv, Int.natCast_add, Int.natCast_mul] at ih ⊢
    rw [y0, y1, y2, x0, x1, x2]
    simp only [Int.cast_ofNat_Int] at ih ⊢
    generalize (fld b m t.X (part f 0) : Int) = a0
    generalize (fld b m t.X (part f 1) : Int) = a1
    generalize (fld b m t.X (part f 2) : Int) = a2
    generalize (fld b m t.Y (part f' 0) : Int) = b0
    generalize (fld b m t.Y (part f' 1) : Int) = b1
    generalize (fld b m t.Y (part f' 2) : Int) = b2
    generalize (t.o : Int) = o
    generalize (t.e : Int) = e
    grind

theorem formT_ge (f f' : Nat → Nat) : ∀ L : List It, (∀ t, t ∈ L → Good b m t) → -(9 * (ws L : Int)) ≤ lsum (formT b m f f') L
  | [], _ => by show -(9 * (0 : Int)) ≤ 0; decide
  | t :: L, h => by
    have ih := formT_ge f f' L fun a ha => h a (by simp [ha])
    have g := h t (by simp)
    have k0 := g.lY (part f' 0); have k1 := g.lY (part f' 1); have k2 := g.lY (part f' 2)
    have l0 := g.lX (part f 0); have l1 := g.lX (part f 1); have l2 := g.lX (part f 2)
    have w : ws (t :: L) = t.e * (t.o * t.o) + ws L := rfl
    have p := prod_ge (x := vT b m t.o t.X f) (y := vT b m t.o t.Y f') (b := 3 * (t.o : Int)) (by simp only [vT, tv]; omega) (by simp only [vT, tv]; omega) (by simp only [vT, tv]; omega) (by simp only [vT, tv]; omega)
    have q := Int.mul_le_mul_of_nonneg_left p (Int.natCast_nonneg t.e)
    have e : (t.e : Int) * -(3 * (t.o : Int) * (3 * (t.o : Int))) = -(9 * ((t.e * (t.o * t.o) : Nat) : Int)) := by
      simp only [Int.natCast_mul]; generalize (t.o : Int) = o; generalize (t.e : Int) = e; grind
    rw [e] at q
    simp only [lsum, formT]; rw [w]; omega
theorem formS_ge (f f' : Nat → Nat) : ∀ L : List It, (∀ t, t ∈ L → Good b m t) → -(12 * (ws L : Int)) ≤ lsum (formS b m f f') L
  | [], _ => by show -(12 * (0 : Int)) ≤ 0; decide
  | t :: L, h => by
    have ih := formS_ge f f' L fun a ha => h a (by simp [ha])
    have g := h t (by simp)
    have k0 := g.lY (part f' 0); have k1 := g.lY (part f' 1); have k2 := g.lY (part f' 2)
    have l0 := g.lX (part f 0); have l1 := g.lX (part f 1); have l2 := g.lX (part f 2)
    have w : ws (t :: L) = t.e * (t.o * t.o) + ws L := rfl
    have e : (t.e : Int) * -(2 * (t.o : Int) * (2 * (t.o : Int))) = -(4 * ((t.e * (t.o * t.o) : Nat) : Int)) := by
      simp only [Int.natCast_mul]; generalize (t.o : Int) = o; generalize (t.e : Int) = e; grind
    have p1 := Int.mul_le_mul_of_nonneg_left (prod_ge (x := vS b m t.X f 0 1) (y := vS b m t.Y f' 0 1) (b := 2 * (t.o : Int)) (by simp only [vS, tv]; omega) (by simp only [vS, tv]; omega) (by simp only [vS, tv]; omega) (by simp only [vS, tv]; omega)) (Int.natCast_nonneg t.e)
    have p2 := Int.mul_le_mul_of_nonneg_left (prod_ge (x := vS b m t.X f 0 2) (y := vS b m t.Y f' 0 2) (b := 2 * (t.o : Int)) (by simp only [vS, tv]; omega) (by simp only [vS, tv]; omega) (by simp only [vS, tv]; omega) (by simp only [vS, tv]; omega)) (Int.natCast_nonneg t.e)
    have p3 := Int.mul_le_mul_of_nonneg_left (prod_ge (x := vS b m t.X f 1 2) (y := vS b m t.Y f' 1 2) (b := 2 * (t.o : Int)) (by simp only [vS, tv]; omega) (by simp only [vS, tv]; omega) (by simp only [vS, tv]; omega) (by simp only [vS, tv]; omega)) (Int.natCast_nonneg t.e)
    rw [e] at p1 p2 p3
    simp only [lsum, formS]; rw [w]; omega

namespace CC
variable (C : CC)
/-- the tables that occur in the certificate are small enough -/
def Ok : Prop := ∀ d, (∀ t, t ∈ C.iT 0 d → Good C.b C.m t) ∧ ∀ t, t ∈ C.iS 0 d → Good C.b C.m t

/-- digits of the entries for page `q` -/
def dL (d : Nat) (f f' : Nat → Nat) (q q1 q2 : Nat) : Nat :=
  dB C.b C.m (C.iS 0 d) (C.iT 0 d) C.M d (part f q) (part f' q) + (dA C.b C.m (C.iS 0 d) (C.iT 0 d) (part f q) (part f' q1) + dA C.b C.m (C.iS 0 d) (C.iT 0 d) (part f q) (part f' q2))
def dN (d : Nat) (f' : Nat → Nat) : Nat :=
  (sg C.b C.m (C.iS 0 d) (C.iT 0 d) (part f' 0) + (sg C.b C.m (C.iS 0 d) (C.iT 0 d) (part f' 1) + sg C.b C.m (C.iS 0 d) (C.iT 0 d) (part f' 2))) + C.shift d
/-- all digits of a row -/
def D (d : Nat) (f f' : Nat → Nat) : Nat := C.dL d f f' 0 1 2 + (C.dL d f f' 1 0 2 + (C.dL d f f' 2 0 1 + C.dN d f'))

variable {C}
theorem cap1 {d : Nat} (hc : C.cap d = true) : C.lam + (27 * ws (C.iT 0 d) + 24 * ws (C.iS 0 d)) ≤ 2 ^ C.c := by
  simp only [cap, Bool.and_eq_true] at hc; exact Nat.le_of_ble_eq_true hc.1
theorem cap2 {d : Nat} (hc : C.cap d = true) : C.M * (C.m * C.m) + 12 * (ws (C.iT 0 d) + ws (C.iS 0 d)) < 2 ^ C.c := by
  simp only [cap, Bool.and_eq_true] at hc; exact Nat.le_of_ble_eq_true hc.2
theorem two_b (C : CC) : 2 ^ C.b = 2 * 2 ^ C.c := by show 2 ^ (C.c + 1) = _; rw [Nat.pow_succ]; omega

theorem D_int (ho : C.Ok) {d : Nat} (hc : C.cap d = true) (f f' : Nat → Nat) (hf : ∀ i, i < C.m → f i < 3) :
    (C.D d f f' : Int) = 2 ^ C.c + C.M * (crel C.m d f f' : Int) - C.lam - C.P0 d f f' := by
  have h1 := cap1 hc
  have h2 : C.shift d = 2 ^ C.c - (C.lam + (27 * ws (C.iT 0 d) + 24 * ws (C.iS 0 d))) := rfl
  have kT := key_T f f' (C.iT 0 d) (ho d).1
  have kS := key_S f f' (C.iS 0 d) (ho d).2
  have h4 : ((2 ^ C.c : Nat) : Int) = 2 ^ C.c := by simp
  have h5 : ((2 ^ C.c - (C.lam + (27 * ws (C.iT 0 d) + 24 * ws (C.iS 0 d))) : Nat) : Int) = ((2 ^ C.c : Nat) : Int) - (C.lam + (27 * ws (C.iT 0 d) + 24 * ws (C.iS 0 d))) := by omega
  have u0 : ((tt C.b C.m (C.iS 0 d) (part f' 0) - dU C.b C.m (C.iS 0 d) (part f 0) (part f' 0) : Nat) : Int) = (tt C.b C.m (C.iS 0 d) (part f' 0) : Int) - dU C.b C.m (C.iS 0 d) (part f 0) (part f' 0) := by
    have := dU_le_tt (ho d).2 (part f 0) (part f' 0); omega
  have u1 : ((tt C.b C.m (C.iS 0 d) (part f' 1) - dU C.b C.m (C.iS 0 d) (part f 1) (part f' 1) : Nat) : Int) = (tt C.b C.m (C.iS 0 d) (part f' 1) : Int) - dU C.b C.m (C.iS 0 d) (part f 1) (part f' 1) := by
    have := dU_le_tt (ho d).2 (part f 1) (part f' 1); omega
  have u2 : ((tt C.b C.m (C.iS 0 d) (part f' 2) - dU C.b C.m (C.iS 0 d) (part f 2) (part f' 2) : Nat) : Int) = (tt C.b C.m (C.iS 0 d) (part f' 2) : Int) - dU C.b C.m (C.iS 0 d) (part f 2) (part f' 2) := by
    have := dU_le_tt (ho d).2 (part f 2) (part f' 2); omega
  rw [← h4, ← crel_eq C.m d f f' hf]
  simp only [D, dL, dN, dB, dA, sg, P0, Int.natCast_add, Int.natCast_mul C.M, Int.natCast_mul 2] at kT kS ⊢
  rw [h2, h5, u0, u1, u2]
  rw [Int.mul_add, Int.mul_add]
  simp only [Int.cast_ofNat_Int] at kT kS ⊢
  omega
theorem D_lt (ho : C.Ok) {d : Nat} (hc : C.cap d = true) (f f' : Nat → Nat) (hf : ∀ i, i < C.m → f i < 3) : C.D d f f' < 2 ^ C.b := by
  have h1 := D_int ho hc f f' hf
  have h2 := cap2 hc
  have h3 := formT_ge f f' (C.iT 0 d) (ho d).1
  have h4 := formS_ge f f' (C.iS 0 d) (ho d).2
  have h5 : C.M * crel C.m d f f' ≤ C.M * (C.m * C.m) := Nat.mul_le_mul_left _ (crel_le C.m d f f')
  have h6 : ((2 ^ C.c : Nat) : Int) = 2 ^ C.c := by simp
  rw [← h6, ← Int.natCast_mul] at h1
  rw [two_b]
  simp only [P0] at h1
  omega

/-! ### Rows -/
theorem small {d : Nat} (hc : C.cap d = true) : 4 * ws (C.iS 0 d) + 6 * ws (C.iT 0 d) < 2 ^ C.b ∧ 8 * ws (C.iS 0 d) + 6 * ws (C.iT 0 d) < 2 ^ C.b ∧ 2 * ws (C.iT 0 d) < 2 ^ C.b := by
  have h1 := cap1 hc
  have h2 := two_b C
  have h3 : 0 < 2 ^ C.c := Nat.pow_pos (by decide)
  omega
theorem dA_lt (ho : C.Ok) {d : Nat} (hc : C.cap d = true) (s s' : Nat → Bool) : dA C.b C.m (C.iS 0 d) (C.iT 0 d) s s' < 2 ^ C.b := by
  have h1 := (small hc).1
  have h2 := dU_le (ho d).2 s s'
  have h3 := dW_le (ho d).1 s s'
  unfold dA; omega
theorem dB_lt (ho : C.Ok) {d : Nat} (hc : C.cap d = true) (s s' : Nat → Bool) : dB C.b C.m (C.iS 0 d) (C.iT 0 d) C.M d s s' < 2 ^ C.b := by
  have h1 := cap2 hc
  have h2 := tt_le (ho d).2 s'
  have h3 := dW_le (ho d).1 s s'
  have h4 : C.M * cX C.m d s s' ≤ C.M * (C.m * C.m) := Nat.mul_le_mul_left _ (cX_le C.m d s s')
  have h5 := two_b C
  unfold dB; omega
theorem sg_lt (ho : C.Ok) {d : Nat} (hc : C.cap d = true) (s' : Nat → Bool) : sg C.b C.m (C.iS 0 d) (C.iT 0 d) s' < 2 ^ C.b := by
  have h1 := (small hc).2.1
  have h2 := sg_le (LS := C.iS 0 d) (ho d).1 s'
  omega

theorem stat_eq (ho : C.Ok) {d : Nat} (hc : C.cap d = true) : C.stat d = pack C.b C.m (C.dN d) := by
  have e : C.stS d = packS C.b C.m (sg C.b C.m (C.iS 0 d) (C.iT 0 d)) := stS_eq (ho d).2 (ho d).1
  unfold stat
  rw [e, xp_packS _ _ _ (sg_lt ho hc) locS_sg 0 (by decide), xp_packS _ _ _ (sg_lt ho hc) locS_sg 1 (by decide), xp_packS _ _ _ (sg_lt ho hc) locS_sg 2 (by decide)]
  unfold dN
  rw [pack_add, pack_add, pack_add, pack_const]; rfl
theorem leafE_eq (ho : C.Ok) {d : Nat} (hc : C.cap d = true) (s : Nat → Bool) {q q1 q2 : Nat} (hq : q < 3) (hq1 : q1 < 3) (hq2 : q2 < 3) :
    C.leafE d q q1 q2 (packS C.b C.m fun s' => C.M * cX C.m d s s') (packS C.b C.m (dU C.b C.m (C.iS 0 d) s)) (packS C.b C.m (dW C.b C.m (C.iT 0 d) s))
      = pack C.b C.m fun f' => dB C.b C.m (C.iS 0 d) (C.iT 0 d) C.M d s (part f' q) + (dA C.b C.m (C.iS 0 d) (C.iT 0 d) s (part f' q1) + dA C.b C.m (C.iS 0 d) (C.iT 0 d) s (part f' q2)) := by
  have e0 : C.tot d = packS C.b C.m (tt C.b C.m (C.iS 0 d)) := tot_eq (ho d).2
  have e1 : Nat.add (packS C.b C.m (dU C.b C.m (C.iS 0 d) s)) (packS C.b C.m (dW C.b C.m (C.iT 0 d) s)) = packS C.b C.m (dA C.b C.m (C.iS 0 d) (C.iT 0 d) s) := by
    unfold dA; rw [packS_add]; rfl
  have e2 : Nat.add (packS C.b C.m fun s' => C.M * cX C.m d s s') (Nat.add (Nat.mul 2 (Nat.sub (packS C.b C.m (tt C.b C.m (C.iS 0 d))) (packS C.b C.m (dU C.b C.m (C.iS 0 d) s)))) (packS C.b C.m (dW C.b C.m (C.iT 0 d) s)))
      = packS C.b C.m (dB C.b C.m (C.iS 0 d) (C.iT 0 d) C.M d s) := by
    unfold dB; rw [packS_add, packS_add, packS_smul C.b 2, packS_sub C.b C.m _ _ (dU_le_tt (ho d).2 s)]; rfl
  unfold leafE
  rw [e0, e1, e2, xp_packS _ _ _ (dB_lt ho hc s) (locS_dB _ _ s) q hq, xp_packS _ _ _ (dA_lt ho hc s) (locS_dA s) q1 hq1, xp_packS _ _ _ (dA_lt ho hc s) (locS_dA s) q2 hq2, pack_add, pack_add]; rfl
theorem leaf_eq (ho : C.Ok) {d : Nat} (hc : C.cap d = true) (s : Nat → Bool) {q q1 q2 : Nat} (hq : q < 3) (hq1 : q1 < 3) (hq2 : q2 < 3) :
    look C.m (C.leaf d q q1 q2) s = pack C.b C.m fun f' => dB C.b C.m (C.iS 0 d) (C.iT 0 d) C.M d s (part f' q) + (dA C.b C.m (C.iS 0 d) (C.iT 0 d) s (part f' q1) + dA C.b C.m (C.iS 0 d) (C.iT 0 d) s (part f' q2)) := by
  have eX : look C.m (C.tabX d) s = packS C.b C.m fun s' => C.M * cX C.m d s s' := tabX_eq C.M d s
  have eS : look C.m (C.tabS d) s = packS C.b C.m (dU C.b C.m (C.iS 0 d) s) := tabS_eq (ho d).2 s
  have eT : look C.m (C.tabT d) s = packS C.b C.m (dW C.b C.m (C.iT 0 d) s) := by
    have ek : C.kap d = packS C.b C.m (kp C.b C.m (C.iT 0 d)) := kap_eq (ho d).1
    unfold tabT
    rw [ek]; exact tabT_eq (ho d).1 (small hc).2.2 s
  unfold leaf
  rw [Cert.look_zipR, Cert.look_zipR, eX, eS, eT]
  exact leafE_eq ho hc s hq hq1 hq2

theorem look_sub3 {α : Type} {k : Nat} (t : T α (k + 3)) (f : Nat → Nat) {q x y z : Nat} (hx : f (k + 2) = x) (hy : f (k + 1) = y) (hz : f k = z) :
    look k (sub3 q x y z t) (part f q) = look (k + 3) t (part f q) := by
  show _ = look k (bif f k == q then (bif f (k + 1) == q then (bif f (k + 2) == q then t.2 else t.1).2 else (bif f (k + 2) == q then t.2 else t.1).1).2
    else (bif f (k + 1) == q then (bif f (k + 2) == q then t.2 else t.1).2 else (bif f (k + 2) == q then t.2 else t.1).1).1) (part f q)
  rw [beq_nat, beq_nat, beq_nat, hx, hy, hz]; rfl

theorem D_local (d : Nat) (f : Nat → Nat) : Local C.m (C.D d f) := by
  intro f1 f2 e
  have hp : ∀ q i, i < C.m → part f1 q i = part f2 q i := fun q i hi => by simp only [part, e i hi]
  have hA : ∀ s q, dA C.b C.m (C.iS 0 d) (C.iT 0 d) s (part f1 q) = dA C.b C.m (C.iS 0 d) (C.iT 0 d) s (part f2 q) := fun s q => locS_dA s _ _ (hp q)
  have hB : ∀ s q, dB C.b C.m (C.iS 0 d) (C.iT 0 d) C.M d s (part f1 q) = dB C.b C.m (C.iS 0 d) (C.iT 0 d) C.M d s (part f2 q) := fun s q => locS_dB _ _ s _ _ (hp q)
  have hs : ∀ q, sg C.b C.m (C.iS 0 d) (C.iT 0 d) (part f1 q) = sg C.b C.m (C.iS 0 d) (C.iT 0 d) (part f2 q) := fun q => locS_sg _ _ (hp q)
  simp only [D, dL, dN, hA, hB, hs]

/-- the inequality for a pair of page functions -/
def Ineq (C : CC) (d : Nat) (f f' : Nat → Nat) : Prop := (C.lam : Int) + C.P0 d f f' ≤ C.M * (crel C.m d f f' : Int)
/-- soundness of the check -/
theorem check_sound (ho : C.Ok) {d x y z : Nat} (hc : C.cap d = true) (hk : C.check d x y z = true) (f f' : Nat → Nat)
    (hf : ∀ i, i < C.m → f i < 3) (hf' : ∀ i, i < C.m → f' i < 3) (hx : f (C.k + 2) = x) (hy : f (C.k + 1) = y) (hz : f C.k = z) : C.Ineq d f f' := by
  have h0 := all3_sound _ C.k _ _ _ hk f fun i hi => hf i (by show i < C.k + 3; omega)
  have e0 : look C.k (sub3 0 x y z (C.leaf d 0 1 2)) (part f 0) = look C.m (C.leaf d 0 1 2) (part f 0) := look_sub3 (α := Nat) (k := C.k) (C.leaf d 0 1 2) f hx hy hz
  have e1 : look C.k (sub3 1 x y z (C.leaf d 1 0 2)) (part f 1) = look C.m (C.leaf d 1 0 2) (part f 1) := look_sub3 (α := Nat) (k := C.k) (C.leaf d 1 0 2) f hx hy hz
  have e2 : look C.k (sub3 2 x y z (C.leaf d 2 0 1)) (part f 2) = look C.m (C.leaf d 2 0 1) (part f 2) := look_sub3 (α := Nat) (k := C.k) (C.leaf d 2 0 1) f hx hy hz
  have h1 : okN C.top (Nat.add (look C.k (sub3 0 x y z (C.leaf d 0 1 2)) (part f 0)) (Nat.add (look C.k (sub3 1 x y z (C.leaf d 1 0 2)) (part f 1)) (Nat.add (look C.k (sub3 2 x y z (C.leaf d 2 0 1)) (part f 2)) (C.stat d)))) = true := h0
  rw [e0, e1, e2] at h1
  rw [leaf_eq ho hc _ (by decide) (by decide) (by decide), leaf_eq ho hc _ (by decide) (by decide) (by decide), leaf_eq ho hc _ (by decide) (by decide) (by decide), stat_eq ho hc] at h1
  have e : Nat.add (pack C.b C.m fun f' => C.dL d f f' 0 1 2) (Nat.add (pack C.b C.m fun f' => C.dL d f f' 1 0 2) (Nat.add (pack C.b C.m fun f' => C.dL d f f' 2 0 1) (pack C.b C.m (C.dN d)))) = pack C.b C.m (C.D d f) := by
    unfold D; rw [pack_add, pack_add, pack_add]; rfl
  have h2 : okN C.top (pack C.b C.m (C.D d f)) = true := by rw [← e]; exact h1
  have h3 : 2 ^ C.c ≤ C.D d f f' := okN_one (c := C.c) (D_local d f) (fun f' => D_lt ho hc f f' hf) h2 f' hf'
  have h4 := D_int ho hc f f' hf
  have h5 : ((2 ^ C.c : Nat) : Int) = 2 ^ C.c := by simp
  rw [← h5] at h4
  unfold Ineq; omega
end CC
end BookCrossing.Cyclic
