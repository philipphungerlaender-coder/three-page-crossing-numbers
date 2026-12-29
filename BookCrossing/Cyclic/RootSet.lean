import BookCrossing.Cyclic.FastRow
import BookCrossing.Cyclic.SetTest
/-!
Lists of a fixed length with few crossings have a type (the root) whose slacks with all other types are small. For every possible root there are two cases:
either all slacks of the root are too large, or all other types belong to a set for which there is a certificate (`SetCert`). One set serves many roots.
-/
namespace BookCrossing.Cyclic
open BookCrossing BookCrossing.Check
open BookCrossing.Num (pack pack_const pack_smul pack_congr Local ones okN sumN)

/-! ### Evaluation -/
noncomputable def evLLL {α : Type} (L : List (List (List Nat))) : (List (List (List Nat)) → α) → α := List.rec (motive := fun _ => (List (List (List Nat)) → α) → α) (fun F => F []) (fun a _ ih F => evLL a fun a => ih fun L => F (a :: L)) L
theorem evLLL_eq {α : Type} : ∀ (L : List (List (List Nat))) (F : List (List (List Nat)) → α), evLLL L F = F L
  | [], _ => rfl
  | a :: L, F => by show evLL a (fun a => evLLL L fun L => F (a :: L)) = _; rw [evLL_eq, evLLL_eq L]
theorem cond_same {b : Bool} {p : Bool → Bool} (h : (bif b then p true else p false) = true) : p b = true := by cases b <;> exact h

/-- A root `c`. The inequalities in `z` hold for all types. For the inequalities in `es` there is the gap of the root in a set, and only the types of the set may violate them. -/
structure RI where
  c : Nat
  z : List (Nat × Nat × Nat)
  es : List ((Nat × Nat × Nat) × Nat)
namespace FC
variable (C : FC)
/-- the rows of the crossings for a list of distances -/
noncomputable def evD {α : Type} (D : List Nat) : (List (Nat × List (List Nat)) → α) → α :=
  List.rec (motive := fun _ => (List (Nat × List (List Nat)) → α) → α) (fun F => F []) (fun d _ ih F => evLL (C.cl d) fun V => ih fun L => F ((d, V) :: L)) D
variable {C}
theorem evD_eq {α : Type} : ∀ (D : List Nat) (F : List (Nat × List (List Nat)) → α), C.evD D F = F (D.map fun d => (d, C.cl d))
  | [], _ => rfl
  | d :: D, F => by show evLL (C.cl d) (fun V => C.evD D fun L => F ((d, V) :: L)) = _; rw [evLL_eq, evD_eq D]; rfl

/-! ### Rows and tests -/
variable (C)
/-- the row for the distance `m - e` -/
noncomputable def zf (K : List (List Nat)) (As : List (List (List Nat))) (V : List (List Nat)) (S s0 one e c : Nat) : Nat :=
  Nat.sub (Nat.add (DC.crN c V 0) (Nat.add S (Nat.mul (Nat.mul C.o s0) one))) (C.nestF e K path As)
/-- the number that is tested, see `yz` -/
noncomputable def yf (J one qp : Nat) (s : Nat × Nat × Nat) (z qc : Nat) : Nat :=
  Nat.sub (Nat.add (Nat.mul s.1 z) (Nat.mul (Nat.sub (Nat.pow 2 C.c) (Nat.add (Nat.mul s.1 (Nat.add J s.2.2)) (Nat.mul (Nat.mul s.2.1 C.u) qc))) one)) (Nat.mul (Nat.mul s.2.1 C.u) qp)
/-- the test `tS`; `iO` tells whether the root belongs to a cluster -/
noncomputable def tf (J one qp top : Nat) (iO : Bool) (s : Nat × Nat × Nat) (X d z c qc : Nat) : Bool :=
  force (C.yf J one qp s z qc) fun y => bif iO then and (okN C.top (Nat.lor y (Nat.lor X C.mo))) (C.opt.all fun e => or (C.mark X e.c) (C.t1 s d y c 0 e.c)) else okN top (Nat.lor y X)
/-- the test for the diagonal, see `dg` -/
noncomputable def df (J t cr z c qc : Nat) : Bool := Nat.ble (Nat.add (C.ext C.b cr c) (Nat.add J t)) (Nat.add (Nat.mul C.u qc) (C.ext C.b z c))
/-- marks at the page functions of a list -/
noncomputable def mks (L : List Nat) : Nat := Nat.mul (Nat.pow 2 C.c) (force (bitL L) (spr C.b C.m))
/-- the tests for a root, from the evaluated parts; `MK` contains the marks of the set for every gap, and `D` the distances with the rows of the crossings -/
noncomputable def rowsT (K : List (List Nat)) (As : List (List (List Nat))) (MK : List Nat) (D : List (Nat × List (List Nat))) (S s0 one qp top J qc : Nat) (r : RI) (iO : Bool) : Bool :=
  allL (fun q : Nat × List (List Nat) => force (C.zf K As q.2 S s0 one (Nat.sub C.m q.1) r.c) fun z => and (bif Nat.beq q.1 0 then C.df J (bif iO then C.mu else 0) (DC.crN r.c q.2 0) z r.c qc else true)
    (and (allL (fun s : Nat × Nat × Nat => C.tf J one qp top iO s 0 (Nat.mod q.1 C.m) z r.c qc) r.z)
      (allL (fun e : (Nat × Nat × Nat) × Nat => C.tf J one qp top iO e.1 (MK.getD (Nat.mod (Nat.add e.2 q.1) C.m) 0) (Nat.mod q.1 C.m) z r.c qc) r.es))) D
/-- The tests for a list of roots. `E` is the set: the page functions for every gap. -/
noncomputable def rootsT (E : Nat → List Nat) (R : List RI) : Bool :=
  evLL (C.fam.map C.bt) fun K => C.evD (List.range (Nat.succ C.m)) fun D => evL ((List.range C.m).map fun e => C.mks (E e)) fun MK =>
    force (sumR (fun B => sumR (fun T => T) B) K) fun s1 => force (C.svF s1 path) fun s => force (Nat.mul C.o s) fun S => force (ones C.b C.m) fun one => force C.qp fun qp => force C.top fun top => force C.J fun J =>
      allL (fun r : RI => evL (C.pth path r.c) fun P => evLLL (P.map fun c => K.map (C.ba c)) fun As => force (C.ext C.b s r.c) fun s0 => force (C.ext C.w C.qt r.c) fun qc =>
        bif C.isO r.c then C.rowsT K As MK D S s0 one qp top J qc r true else C.rowsT K As MK D S s0 one qp top J qc r false) R
variable {C}
theorem zf_eq (h : C.Cap) {d : Nat} (hd : d ≤ C.m) {f : Nat → Nat} (hf : ∀ i, i < C.m → f i < 3) :
    C.zf (C.fam.map C.bt) ((C.pth path (code C.m f)).map fun c => (C.fam.map C.bt).map (C.ba c)) (C.cl d) (Nat.mul C.o (C.sv 0 path)) (C.ext C.b (C.sv 0 path) (code C.m f)) (ones C.b C.m) (Nat.sub C.m d) (code C.m f) = C.zr d (code C.m f) := by
  unfold zf zr
  rw [cl_fast d hf, show Nat.sub C.m d = C.m - d from rfl, nest_fast h hd path path_ok f hf, sv_rot h d]
theorem tf_eq (s : Nat × Nat × Nat) (X d z c : Nat) : C.tf C.J (ones C.b C.m) C.qp C.top (C.isO c) s X d z c (C.ext C.w C.qt c) = C.tS s X d z c := rfl
theorem mks_sound {L : List Nat} {f : Nat → Nat} (hf : ∀ i, i < C.m → f i < 3) (h : C.mark (C.mks L) (code C.m f) = true) : code C.m f ∈ L := by
  have e1 : C.mks L = pack C.b C.m fun f => 2 ^ C.c * dig 1 C.m (bitL L) f := by
    show 2 ^ C.c * force (bitL L) (spr C.b C.m) = _
    rw [force_eq, spr_eq, pack_smul]
  have h1 : ∀ f, dig 1 C.m (bitL L) f < 2 := fun f => by
    have := dig_lt 1 C.m (bitL L) f; simpa using this
  have hl : Local C.m fun f => 2 ^ C.c * dig 1 C.m (bitL L) f := fun f f' e => by
    show 2 ^ C.c * dig 1 C.m (bitL L) f = 2 ^ C.c * dig 1 C.m (bitL L) f'
    rw [dig_congr 1 C.m _ f f' e]
  have hb : ∀ f, 2 ^ C.c * dig 1 C.m (bitL L) f < 2 ^ C.b := fun f => by
    have := Nat.mul_le_mul_left (2 ^ C.c) (Nat.le_of_lt_succ (h1 f))
    have e : 2 ^ C.b = 2 ^ C.c * 2 := Nat.pow_succ 2 C.c
    have := Nat.pow_pos (n := C.c) (show 0 < 2 by decide)
    omega
  rw [mark_dig _ f hf, e1, dig_pack C.b C.m _ hl hb f hf, Nat.testBit_two_pow_mul, Nat.sub_self] at h
  apply bitL_sound
  rw [testBit_dig C.m _ f hf]
  simp only [ge_iff_le, Nat.le_refl, decide_true, Bool.true_and] at h
  exact h
/-- what the test gives for a root -/
theorem rootsT_row (h : C.Facts) {E : Nat → List Nat} {R : List RI} (ht : C.rootsT E R = true) {r : RI} (hr : r ∈ R) {f : Nat → Nat} (hf : ∀ i, i < C.m → f i < 3) (hc : code C.m f = r.c) {d : Nat} (hd : d ≤ C.m) :
    (d = 0 → C.dg (bif C.isO r.c then C.mu else 0) r.c = true) ∧ (∀ s, s ∈ r.z → C.tS s 0 (d % C.m) (C.zr d (code C.m f)) (code C.m f) = true) ∧
      ∀ e, e ∈ r.es → C.tS e.1 (((List.range C.m).map fun e => C.mks (E e)).getD ((e.2 + d) % C.m) 0) (d % C.m) (C.zr d (code C.m f)) (code C.m f) = true := by
  unfold rootsT at ht
  rw [evLL_eq, evD_eq, evL_eq, force_eq, force_eq, force_eq, force_eq, force_eq, force_eq, force_eq, su_fast, svF_eq] at ht
  have h1 := allL_sound ht _ hr
  rw [evL_eq, evLLL_eq, force_eq, force_eq] at h1
  have h2 := cond_same (p := fun iO => C.rowsT _ _ _ _ _ _ _ _ _ _ _ r iO) h1
  unfold rowsT at h2
  have h3 := allL_sound h2 (d, C.cl d) (List.mem_map.mpr ⟨d, List.mem_range.mpr (by omega), rfl⟩)
  rw [force_eq, Bool.and_eq_true, Bool.and_eq_true] at h3
  rw [← hc, zf_eq h.cap hd hf] at h3
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    subst h0
    have h4 := h3.1
    rw [cl_fast 0 hf] at h4
    rw [← hc]; exact h4
  · intro s hs
    have h4 := allL_sound h3.2.1 _ hs
    rw [tf_eq] at h4
    exact h4
  · intro e he
    have h4 := allL_sound h3.2.2 _ he
    rw [tf_eq] at h4
    exact h4
/-- an inequality for all types -/
theorem rootsT_all (h : C.Facts) (hG : Geo C.m) {E : Nat → List Nat} {R : List RI} (ht : C.rootsT E R = true) {r : RI} (hr : r ∈ R) {s : Nat × Nat × Nat} (he : s ∈ r.z) (hs : s ∈ C.sup)
    {x : Ty C.m} (hx : code C.m (rel x) = r.c) (y : Ty C.m) : 0 ≤ Sl C s x y := by
  obtain ⟨d, h1, h2, h3⟩ := Sl_sl hG h.opt s x y
  have h4 := (rootsT_row h ht hr (rel_lt x) hx h1).2.1 s he
  rw [h3, ← h2]
  exact (tS_sound h hs (rel_lt x) (rel_lt y) h4).resolve_left (by rw [mark_zero]; decide)
/-- every type belongs to the set, or the inequality holds -/
theorem rootsT_set (h : C.Facts) (hG : Geo C.m) {E : Nat → List Nat} {R : List RI} (ht : C.rootsT E R = true) {r : RI} (hr : r ∈ R) {s : Nat × Nat × Nat} {g : Nat} (he : (s, g) ∈ r.es) (hs : s ∈ C.sup)
    {x : Ty C.m} (hx : code C.m (rel x) = r.c) (y : Ty C.m) : code C.m (rel y) ∈ E ((g + dist x y) % C.m) ∨ 0 ≤ Sl C s x y := by
  obtain ⟨d, h1, h2, h3⟩ := Sl_sl hG h.opt s x y
  have h4 := (rootsT_row h ht hr (rel_lt x) hx h1).2.2 (s, g) he
  rw [h3, ← h2]
  rcases tS_sound h hs (rel_lt x) (rel_lt y) h4 with h5 | h5
  · left
    have h6 : (g + d) % C.m < C.m := Nat.mod_lt _ (Nat.succ_pos _)
    have h7 : (g + d % C.m) % C.m = (g + d) % C.m := Nat.add_mod_mod _ _ _
    rw [h7]
    have h5 : C.mark (((List.range C.m).map fun e => C.mks (E e)).getD ((g + d) % C.m) 0) (code C.m (rel y)) = true := h5
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h6] at h5
    exact mks_sound (rel_lt y) h5
  · right; exact h5
end FC
end BookCrossing.Cyclic
