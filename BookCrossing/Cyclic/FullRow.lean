import BookCrossing.Cyclic.Full
/-! The packed rows of a certificate with functions on all types, and the tests for them. -/
namespace BookCrossing.Cyclic
open BookCrossing BookCrossing.Check
open BookCrossing.Num (W W_pos upd pack pack_lt pack_add pack_smul pack_const pack_congr pack_sumN ones ones_lt join join_eq Local local_upd split_mod split_div okN okN_one okN_or sumN sumN_congr sumN_comm sumN_mul sumN_add)
namespace FC
variable (C : FC)

/-! ### Crossings -/
/-- number of edges on page `q` at the first vertex that cross the edge to `j` at the second vertex, if both are on the same page -/
noncomputable def cj (d c j q : Nat) : Nat := sumK C.m fun i => bif and (Nat.beq (uncode c i) q) (X C.m d i j) then 1 else 0
/-- packed row of the crossings, multiplied by `M` -/
noncomputable def cro (d c : Nat) : Nat := sumK C.m fun j => sumK 3 fun q => Nat.mul (C.cj d c j q) (msk C.b j q C.M C.m)
variable {C}
theorem cro_eq (d : Nat) (f : Nat → Nat) (hf : ∀ i, i < C.m → f i < 3) : C.cro d (code C.m f) = pack C.b C.m fun f' => C.M * crel C.m d f f' := by
  have e1 : ∀ j q, C.cj d (code C.m f) j q = sumN C.m fun i => bif (f i == q) && X C.m d i j then 1 else 0 := by
    intro j q; unfold cj; rw [sumK_eq]
    apply sumN_congr; intro i hi; rw [uncode_code hf i hi, beq_nat]
  have e2 : (pack C.b C.m fun f' => C.M * crel C.m d f f') = pack C.b C.m fun f' => sumN C.m fun j => sumN 3 fun q => (sumN C.m fun i => bif (f i == q) && X C.m d i j then 1 else 0) * sel j q (fun _ => C.M) f' := by
    apply pack_congr3; intro f' h3
    unfold crel; rw [sumN_comm, ← sumN_mul]
    apply sumN_congr; intro j _
    have hj := h3 j
    unfold sel
    match hx : f' j, hj with
    | 0, _ => simp [sumN, Nat.beq, Nat.mul_comm]
    | 1, _ => simp [sumN, Nat.beq, Nat.mul_comm]
    | 2, _ => simp [sumN, Nat.beq, Nat.mul_comm]
  rw [e2, pack_sumN]
  unfold cro; rw [sumK_eq]
  apply sumN_congr; intro j hj
  rw [sumK_eq, pack_sumN]
  apply sumN_congr; intro q hq
  show C.cj d (code C.m f) j q * msk C.b j q C.M C.m = _
  rw [e1, pack_smul, msk_eq C.b C.M hq C.m hj]

/-! ### Rows of the slacks -/
variable (C)
/-- the constant that is added to the slacks -/
def J : Nat := Nat.mul (Nat.mul 6 C.idx.length) (Nat.mul C.o C.o)
/-- packed row of `M C(x, y) - P(x, y) + J` -/
noncomputable def zr (d c : Nat) : Nat :=
  Nat.sub (Nat.add (C.cro d c) (Nat.add (Nat.mul C.o (C.sv d path)) (Nat.mul (Nat.mul C.o (C.ext C.b (C.sv 0 path) c)) (ones C.b C.m)))) (C.nest d path c)
def zv (d : Nat) (f f' : Nat → Nat) : Nat := C.M * crel C.m d f f' + (C.o * C.ns d path f' + C.o * C.ns 0 path f) - C.nv d path f f'
/-- size conditions -/
structure Cap : Prop where
  v0 : 0 < C.v
  vb : C.v ≤ C.b
  wb : C.w ≤ C.b
  n1 : 6 * (C.idx.length * (2 ^ C.v * 2 ^ C.v)) < 2 ^ C.b
  n2 : 6 * (C.idx.length * 2 ^ C.v) < 2 ^ C.b
  n3 : ∀ s, s ∈ C.sup → s.1 * (C.M * (C.m * C.m) + 2 * (C.o * (6 * (C.idx.length * 2 ^ C.v)))) < 2 ^ C.c
  n4 : ∀ s, s ∈ C.sup → s.1 * (C.J + s.2.2) + 2 * (s.2.1 * C.u * 2 ^ C.w) ≤ 2 ^ C.c
  n5 : C.M * (C.m * C.m) + 2 * (C.o * (6 * (C.idx.length * 2 ^ C.v))) < 2 ^ C.b
variable {C}
theorem path_ok : ∀ q, q ∈ path → 0 < q ∧ q < 3 := by decide
theorem ns_le6 (d : Nat) (f : Nat → Nat) : C.ns d path f ≤ 6 * (C.idx.length * 2 ^ C.v) := ns_le d path f
theorem zv_le (d : Nat) (f f' : Nat → Nat) : C.zv d f f' ≤ C.M * (C.m * C.m) + 2 * (C.o * (6 * (C.idx.length * 2 ^ C.v))) := by
  have h1 := Nat.mul_le_mul_left C.M (crel_le C.m d f f')
  have h2 := Nat.mul_le_mul_left C.o (ns_le6 (C := C) d f')
  have h3 := Nat.mul_le_mul_left C.o (ns_le6 (C := C) 0 f)
  unfold zv; omega
theorem zv_int (h : C.Cap) (d : Nat) (f f' : Nat → Nat) : (C.zv d f f' : Int) = C.M * (crel C.m d f f' : Int) - C.P0 d f f' + C.J := by
  have h1 := nv_le_ns h.v0 d path f f'
  have h2 := np_nv (C := C) d path f f'
  have e : (path.length + 1) * C.idx.length * (C.o * C.o) = C.J := rfl
  rw [e] at h2
  have h3 : C.nv d path f f' + C.zv d f f' = C.M * crel C.m d f f' + (C.o * C.ns d path f' + C.o * C.ns 0 path f) := by unfold zv; omega
  have h4 := congrArg (Nat.cast (R := Int)) h3
  simp only [Int.natCast_add, Int.natCast_mul] at h4
  unfold P0; omega
theorem zv_local (d : Nat) (f : Nat → Nat) : Local C.m (C.zv d f) := by
  intro f1 f2 e
  unfold zv
  rw [ns_local d path f1 f2 e, nv_local d path f f1 f2 e]
  have : crel C.m d f f1 = crel C.m d f f2 := crel_congr d (fun _ _ => rfl) e
  rw [this]
theorem zr_eq (h : C.Cap) (d : Nat) (f : Nat → Nat) (hf : ∀ i, i < C.m → f i < 3) : C.zr d (code C.m f) = pack C.b C.m (C.zv d f) := by
  have hs : ∀ d, C.sv d path = pack C.b C.m (C.ns d path) := fun d => sv_eq h.vb d path path_ok h.n2
  have h0 : C.ext C.b (C.sv 0 path) (code C.m f) = C.ns 0 path f := by
    have hl : ∀ f, C.ns 0 path f < 2 ^ C.b := fun f => Nat.lt_of_le_of_lt (ns_le6 0 f) h.n2
    rw [ext_eq (Nat.le_refl _) _ f hf, hs, dig_pack C.b C.m _ (ns_local 0 path) hl f hf, Nat.mod_eq_of_lt (hl f)]
  show (C.cro d (code C.m f) + (C.o * C.sv d path + C.o * C.ext C.b (C.sv 0 path) (code C.m f) * ones C.b C.m)) - C.nest d path (code C.m f) = _
  rw [h0, hs, cro_eq d f hf, nest_eq h.vb d path path_ok h.n1 f hf, ← pack_smul, ← pack_const, ← pack_add, ← pack_add, pack_sub]
  · rfl
  · intro f'
    have := nv_le_ns h.v0 d path f f'
    omega

/-! ### Bounds for the diagonal -/
variable (C)
def qv (f : Nat → Nat) : Nat := dig C.b C.m C.qt f % 2 ^ C.w
noncomputable def qp : Nat := Nat.land C.qt (C.low C.w)
variable {C}
theorem qv_lt (f : Nat → Nat) : C.qv f < 2 ^ C.w := Nat.mod_lt _ (Nat.pow_pos (by decide))
theorem qv_local : Local C.m C.qv := fun f f' h => by unfold qv; rw [dig_congr C.b C.m _ f f' h]
theorem qp_eq (h : C.Cap) : C.qp = pack C.b C.m C.qv := land_dig h.wb C.m _

/-! ### The numbers that are tested -/
variable (C)
noncomputable def yn (s : Nat × Nat × Nat) (d c : Nat) : Nat :=
  Nat.sub (Nat.add (Nat.mul s.1 (C.zr d c)) (Nat.mul (Nat.sub (Nat.pow 2 C.c) (Nat.add (Nat.mul s.1 (Nat.add C.J s.2.2)) (Nat.mul (Nat.mul s.2.1 C.u) (C.ext C.w C.qt c)))) (ones C.b C.m)))
    (Nat.mul (Nat.mul s.2.1 C.u) C.qp)
def yv (s : Nat × Nat × Nat) (d : Nat) (f f' : Nat → Nat) : Nat := s.1 * C.zv d f f' + (2 ^ C.c - (s.1 * (C.J + s.2.2) + s.2.1 * C.u * C.qv f)) - s.2.1 * C.u * C.qv f'
noncomputable def top : Nat := Nat.mul (Nat.pow 2 C.c) (ones C.b C.m)
variable {C}
theorem qv_le (h : C.Cap) {s : Nat × Nat × Nat} (hs : s ∈ C.sup) (f f' : Nat → Nat) : s.1 * (C.J + s.2.2) + s.2.1 * C.u * C.qv f + s.2.1 * C.u * C.qv f' ≤ 2 ^ C.c := by
  have h1 := h.n4 s hs
  have h2 := Nat.mul_le_mul_left (s.2.1 * C.u) (Nat.le_of_lt (qv_lt (C := C) f))
  have h3 := Nat.mul_le_mul_left (s.2.1 * C.u) (Nat.le_of_lt (qv_lt (C := C) f'))
  omega
theorem yn_eq (h : C.Cap) {s : Nat × Nat × Nat} (hs : s ∈ C.sup) (d : Nat) (f : Nat → Nat) (hf : ∀ i, i < C.m → f i < 3) : C.yn s d (code C.m f) = pack C.b C.m (C.yv s d f) := by
  have h0 : C.ext C.w C.qt (code C.m f) = C.qv f := ext_eq h.wb _ f hf
  show (s.1 * C.zr d (code C.m f) + (2 ^ C.c - (s.1 * (C.J + s.2.2) + s.2.1 * C.u * C.ext C.w C.qt (code C.m f))) * ones C.b C.m) - s.2.1 * C.u * C.qp = _
  rw [h0, zr_eq h d f hf, qp_eq h, ← pack_smul, ← pack_const, ← pack_add, ← pack_smul, pack_sub]
  · rfl
  · intro f'; have := qv_le h hs f f'; omega
theorem yv_lt (h : C.Cap) {s : Nat × Nat × Nat} (hs : s ∈ C.sup) (d : Nat) (f f' : Nat → Nat) : C.yv s d f f' < 2 ^ (C.c + 1) := by
  have h1 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left s.1 (zv_le (C := C) d f f')) (h.n3 s hs)
  unfold yv; rw [Nat.pow_succ]; omega
theorem yv_local (s : Nat × Nat × Nat) (d : Nat) (f : Nat → Nat) : Local C.m (C.yv s d f) := fun f1 f2 e => by unfold yv; rw [zv_local d f f1 f2 e, qv_local f1 f2 e]

variable (C)
/-- the inequality for two page functions with the distance `d` of the gaps; `t` is the value of the cluster term -/
def IneqF (d : Nat) (f f' : Nat → Nat) (t : Int) (s : Nat × Nat × Nat) : Prop :=
  (s.1 : Int) * (s.2.2 + (C.P0 d f f' + C.mu * t)) + s.2.1 * (C.u * (C.qv f : Int) + C.u * (C.qv f' : Int)) ≤ s.1 * (C.M * (crel C.m d f f' : Int))
/-- the inequality for the diagonal -/
def DiagF (f : Nat → Nat) (t : Int) : Prop := C.P0 0 f f + C.mu * t ≤ C.u * (C.qv f : Int)
variable {C}
theorem ineq_of_yv (h : C.Cap) {s : Nat × Nat × Nat} (hs : s ∈ C.sup) {d : Nat} {f f' : Nat → Nat} {t : Int} (h1 : ((2 ^ C.c : Nat) : Int) + s.1 * (C.mu * t) ≤ C.yv s d f f') : C.IneqF d f f' t s := by
  have h2 := qv_le h hs f f'
  have h3 : C.yv s d f f' + (s.1 * (C.J + s.2.2) + s.2.1 * C.u * C.qv f + s.2.1 * C.u * C.qv f') = s.1 * C.zv d f f' + 2 ^ C.c := by unfold yv; omega
  have h4 := congrArg (Nat.cast (R := Int)) h3
  simp only [Int.natCast_add, Int.natCast_mul] at h4
  rw [zv_int h] at h4
  unfold IneqF
  have e1 : (s.1 : Int) * (s.2.2 + (C.P0 d f f' + C.mu * t)) = s.1 * s.2.2 + (s.1 * C.P0 d f f' + s.1 * (C.mu * t)) := by rw [Int.mul_add, Int.mul_add]
  have e2 : (s.2.1 : Int) * (C.u * (C.qv f : Int) + C.u * (C.qv f' : Int)) = s.2.1 * C.u * C.qv f + s.2.1 * C.u * C.qv f' := by rw [Int.mul_add, Int.mul_assoc, Int.mul_assoc]
  have e3 : (s.1 : Int) * (C.M * (crel C.m d f f' : Int) - C.P0 d f f' + C.J) = s.1 * (C.M * (crel C.m d f f' : Int)) - s.1 * C.P0 d f f' + s.1 * C.J := by rw [Int.mul_add, Int.mul_sub]
  have e4 : (s.1 : Int) * ((C.J : Int) + s.2.2) = s.1 * C.J + s.1 * s.2.2 := Int.mul_add _ _ _
  rw [e3, e4] at h4
  rw [e1, e2]
  omega

variable (C)
/-- test for the diagonal; `t` is the value of the cluster term, multiplied by its weight -/
noncomputable def dg (t c : Nat) : Bool :=
  Nat.ble (Nat.add (C.ext C.b (C.cro 0 c) c) (Nat.add C.J t)) (Nat.add (Nat.mul C.u (C.ext C.w C.qt c)) (C.ext C.b (C.zr 0 c) c))
/-- all tests for the row with the index `c` -/
noncomputable def rowT (d c : Nat) : Bool :=
  and (List.rec (motive := fun _ => Bool) true (fun s _ ih => and (okN C.top (C.yn s d c)) ih) C.sup) (bif Nat.beq d 0 then C.dg 0 c else true)
/-- number whose digits have the top bit set at the types of the clusters -/
noncomputable def mo : Nat := Nat.land (List.rec (motive := fun _ => Nat) 0 (fun e _ ih => Nat.add (Nat.pow 2 (Nat.add (Nat.mul C.b e.c) C.c)) ih) C.opt) (C.low C.b)
noncomputable def moT : Bool := allC C.b (fun c' z => or (Nat.blt z (Nat.pow 2 C.c)) (C.opt.any fun j => Nat.beq j.c c')) C.m 0 C.mo
/-- the same for a type of a cluster: the digits of the types of the clusters are tested one by one -/
noncomputable def rowO (d c : Nat) : Bool :=
  and (List.rec (motive := fun _ => Bool) true (fun s _ ih => and (and (okN C.top (Nat.lor (C.yn s d c) C.mo)) (C.opt.all fun e => Nat.ble (Nat.add (Nat.pow 2 C.c) (Nat.mul (Nat.mul s.1 C.mu) (sgn C.opt C.m d c e.c)))
    (Nat.add (C.ext C.b (C.yn s d c) e.c) (Nat.mul s.1 C.mu)))) ih) C.sup) (bif Nat.beq d 0 then C.dg C.mu c else true)
variable {C}
theorem list_and {ι : Type} (p : ι → Bool) : ∀ L : List ι, List.rec (motive := fun _ => Bool) true (fun s _ ih => and (p s) ih) L = true → ∀ s, s ∈ L → p s = true
  | [], _, s, hs => absurd hs List.not_mem_nil
  | a :: L, h, s, hs => by
    have h' : (p a && List.rec (motive := fun _ => Bool) true (fun s _ ih => and (p s) ih) L) = true := h
    rw [Bool.and_eq_true] at h'
    rcases List.mem_cons.mp hs with e | e
    · rw [e]; exact h'.1
    · exact list_and p L h'.2 s e
theorem dg_sound (h : C.Cap) {t : Nat} {f : Nat → Nat} (hf : ∀ i, i < C.m → f i < 3) (h1 : C.dg t (code C.m f) = true) : C.P0 0 f f + t ≤ C.u * (C.qv f : Int) := by
  have h2 := Nat.le_of_ble_eq_true h1
  have hM : ∀ f', C.M * crel C.m 0 f f' < 2 ^ C.b := fun f' => Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul_left C.M (crel_le C.m 0 f f')) (Nat.le_add_right _ _)) h.n5
  have hz : ∀ f', C.zv 0 f f' < 2 ^ C.b := fun f' => Nat.lt_of_le_of_lt (zv_le 0 f f') h.n5
  have lc : Local C.m fun f' => C.M * crel C.m 0 f f' := fun f1 f2 e => by
    have : crel C.m 0 f f1 = crel C.m 0 f f2 := crel_congr 0 (fun _ _ => rfl) e
    show C.M * _ = C.M * _; rw [this]
  have h3 : C.M * crel C.m 0 f f + (C.J + t) ≤ C.u * C.qv f + C.zv 0 f f := by
    have e1 : C.ext C.b (C.cro 0 (code C.m f)) (code C.m f) = C.M * crel C.m 0 f f := by
      rw [ext_eq (Nat.le_refl _) _ f hf, cro_eq 0 f hf, dig_pack C.b C.m _ lc hM f hf, Nat.mod_eq_of_lt (hM f)]
    have e2 : C.ext C.b (C.zr 0 (code C.m f)) (code C.m f) = C.zv 0 f f := by
      rw [ext_eq (Nat.le_refl _) _ f hf, zr_eq h 0 f hf, dig_pack C.b C.m _ (zv_local 0 f) hz f hf, Nat.mod_eq_of_lt (hz f)]
    have e3 : C.ext C.w C.qt (code C.m f) = C.qv f := ext_eq h.wb _ f hf
    rw [← e1, ← e2, ← e3]; exact h2
  have h4 := zv_int h 0 f f
  have h5 := Int.ofNat_le.mpr h3
  simp only [Int.natCast_add, Int.natCast_mul] at h5
  omega
theorem rowT_sound (h : C.Cap) {d : Nat} {f : Nat → Nat} (hf : ∀ i, i < C.m → f i < 3) (h1 : C.rowT d (code C.m f) = true) :
    (∀ s, s ∈ C.sup → ∀ f' : Nat → Nat, (∀ i, i < C.m → f' i < 3) → C.IneqF d f f' 0 s) ∧ (d = 0 → C.DiagF f 0) := by
  have h2 : (List.rec (motive := fun _ => Bool) true (fun s _ ih => and (okN C.top (C.yn s d (code C.m f))) ih) C.sup && (bif Nat.beq d 0 then C.dg 0 (code C.m f) else true)) = true := h1
  rw [Bool.and_eq_true] at h2
  refine ⟨fun s hs f' hf' => ?_, fun e => ?_⟩
  · have h3 := list_and _ _ h2.1 s hs
    rw [yn_eq h hs d f hf] at h3
    have h4 : 2 ^ C.c ≤ C.yv s d f f' := okN_one (c := C.c) (yv_local s d f) (yv_lt h hs d f) h3 f' hf'
    apply ineq_of_yv h hs
    have h5 := Int.ofNat_le.mpr h4
    simp only [Int.mul_zero, Int.add_zero]; exact h5
  · subst e
    have h3 := dg_sound h (t := 0) hf h2.2
    unfold DiagF; simpa using h3
theorem mo_eq : C.mo = pack C.b C.m fun f => dig C.b C.m C.mo f := by
  have hp : 0 < 2 ^ C.b := Nat.pow_pos (by decide)
  have h1 : ∃ X, C.mo = X &&& ((2 ^ C.b - 1) * ones C.b C.m) := ⟨_, rfl⟩
  obtain ⟨X, h1⟩ := h1
  have h2 := land_dig (Nat.le_refl C.b) C.m X
  have hl : Local C.m fun f => dig C.b C.m X f % 2 ^ C.b := fun f f' h => by
    show dig C.b C.m X f % 2 ^ C.b = dig C.b C.m X f' % 2 ^ C.b
    rw [dig_congr C.b C.m X f f' h]
  rw [h1, h2]
  apply pack_congr3; intro f hf
  exact (dig_pack C.b C.m _ hl (fun f => Nat.mod_lt _ hp) f fun i _ => hf i).symm
theorem rowO_sound (h : C.Cap) (hm : C.moT = true) {d : Nat} {f : Nat → Nat} (hf : ∀ i, i < C.m → f i < 3) (h1 : C.rowO d (code C.m f) = true) :
    (∀ s, s ∈ C.sup → ∀ f' : Nat → Nat, (∀ i, i < C.m → f' i < 3) → C.IneqF d f f' ((sgn C.opt C.m d (code C.m f) (code C.m f') : Int) - 1) s) ∧ (d = 0 → C.DiagF f 1) := by
  have h2 : (List.rec (motive := fun _ => Bool) true (fun s _ ih => and (and (okN C.top (Nat.lor (C.yn s d (code C.m f)) C.mo)) (C.opt.all fun e => Nat.ble (Nat.add (Nat.pow 2 C.c) (Nat.mul (Nat.mul s.1 C.mu) (sgn C.opt C.m d (code C.m f) e.c)))
    (Nat.add (C.ext C.b (C.yn s d (code C.m f)) e.c) (Nat.mul s.1 C.mu)))) ih) C.sup && (bif Nat.beq d 0 then C.dg C.mu (code C.m f) else true)) = true := h1
  rw [Bool.and_eq_true] at h2
  refine ⟨fun s hs f' hf' => ?_, fun e => ?_⟩
  · have h3 : (okN C.top (Nat.lor (C.yn s d (code C.m f)) C.mo) && (C.opt.all fun e => Nat.ble (2 ^ C.c + s.1 * C.mu * sgn C.opt C.m d (code C.m f) e.c)
        (C.ext C.b (C.yn s d (code C.m f)) e.c + s.1 * C.mu))) = true := list_and _ _ h2.1 s hs
    rw [Bool.and_eq_true] at h3
    obtain ⟨h4, h5⟩ := h3
    rw [yn_eq h hs d f hf] at h4 h5
    have h7 : 2 ^ C.c + s.1 * C.mu * sgn C.opt C.m d (code C.m f) (code C.m f') ≤ C.yv s d f f' + s.1 * C.mu := by
      by_cases hc : ∃ e, e ∈ C.opt ∧ e.c = code C.m f'
      · obtain ⟨e, h8, h9⟩ := hc
        have h10 := Nat.le_of_ble_eq_true (List.all_eq_true.mp h5 e h8)
        rw [h9, ext_eq (Nat.le_refl _) _ f' hf', dig_pack C.b C.m _ (yv_local s d f) (yv_lt h hs d f) f' hf', Nat.mod_eq_of_lt (show C.yv s d f f' < 2 ^ C.b from yv_lt h hs d f f')] at h10
        exact h10
      · have h8 : sgn C.opt C.m d (code C.m f) (code C.m f') = 1 := by
          have h9 : get C.opt (code C.m f') = none := by
            cases h10 : get C.opt (code C.m f') with
            | none => rfl
            | some e => exact absurd ⟨e, get_some h10⟩ hc
          unfold sgn; rw [h9]; cases get C.opt (code C.m f) <;> rfl
        rw [mo_eq] at h4
        have h9 := okN_or (c := C.c) (yv_local s d f) (fun f f' h => dig_congr C.b C.m _ f f' h) (yv_lt h hs d f) (fun f => dig_lt C.b C.m _ f) h4 f' hf'
        have h10 : 2 ^ C.c ≤ C.yv s d f f' := by
          rcases h9 with h9 | h9
          · exact h9
          · exfalso
            have h11 := allC_sound C.b _ C.m 0 _ hm f' hf'
            rw [Nat.zero_add] at h11
            have h12 : (Nat.blt (dig C.b C.m C.mo f') (2 ^ C.c) || C.opt.any fun j => Nat.beq j.c (code C.m f')) = true := h11
            rw [Bool.or_eq_true] at h12
            rcases h12 with h12 | h12
            · have : dig C.b C.m C.mo f' < 2 ^ C.c := Nat.le_of_ble_eq_true h12
              omega
            · rw [List.any_eq_true] at h12
              obtain ⟨e, h13, h14⟩ := h12
              exact hc ⟨e, h13, Nat.eq_of_beq_eq_true h14⟩
        rw [h8, Nat.mul_one]; omega
    apply ineq_of_yv h hs
    have h8 := Int.ofNat_le.mpr h7
    simp only [Int.natCast_add, Int.natCast_mul] at h8 ⊢
    rw [Int.mul_sub, Int.mul_sub, Int.mul_one, ← Int.mul_assoc]; omega
  · subst e
    have h3 := dg_sound h (t := C.mu) hf h2.2
    unfold DiagF; rw [Int.mul_one]; exact h3
end FC
end BookCrossing.Cyclic
