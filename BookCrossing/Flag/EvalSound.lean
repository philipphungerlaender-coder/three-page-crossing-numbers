import BookCrossing.Flag.Eval
/-! The numbers computed by the kernel have the values of the terms as digits. -/
namespace BookCrossing.Flag
open BookCrossing BookCrossing.Num

theorem jn_eq (e x y z : Nat) : jn e x y z = x + W 48 e * (y + W 48 e * z) := by
  show x + (y + z <<< (48 * 3 ^ e)) <<< (48 * 3 ^ e) = x + 2 ^ (48 * 3 ^ e) * (y + 2 ^ (48 * 3 ^ e) * z)
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.mul_comm z, Nat.mul_comm (y + _)]
theorem stN_cast (e c : Nat) (g : Nat → Nat) : ((stN e c g : Nat) : Int) = st e c fun x => (g x : Int) := by
  unfold stN st
  cases Nat.blt e 6
  · rfl
  · simp only [Bool.cond_true, jn_eq, Int.natCast_add, Int.natCast_mul]
theorem frc_eq {n : Nat} (h : n < 3) (k : Nat → Nat) : frc n k = k n := by
  match n, h with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
theorem nsum_cast (F : List Nat → Nat) : ∀ L, ((nsum F L : Nat) : Int) = lsum (fun R => (F R : Int)) L
  | [] => rfl
  | R :: L => by
    show ((F R + nsum F L : Nat) : Int) = _
    rw [Int.natCast_add, nsum_cast F L]; rfl

theorem dig_shift (X a b c : Nat) : Nat.mod (Nat.shiftRight (Nat.shiftRight (Nat.shiftRight X (Nat.mul 16 a)) (Nat.mul 16 b)) (Nat.mul 16 c)) 65536 = dig X (a + b + c) := by
  show (X >>> (16 * a) >>> (16 * b) >>> (16 * c)) % 65536 = (X >>> (16 * (a + b + c))) % 65536
  rw [← Nat.shiftRight_add, ← Nat.shiftRight_add, Nat.mul_add, Nat.mul_add, Nat.add_assoc]

theorem ev3_eq (p : Nat → Nat) (X e0 s0 e1 s1 e2 s2 : Nat) (h01 : e0 ≠ e1) (h02 : e0 ≠ e2) (h12 : e1 ≠ e2) (f : Nat → Nat) :
    ((ev3 p X e0 (16 * s0) (f e0) e1 (16 * s1) (f e1) e2 (16 * s2) (f e2) : Nat) : Int) = PS [e0, e1, e2] (fun f => (dig X (s0 * p (f e0) + s1 * p (f e1) + s2 * p (f e2)) : Int)) f := by
  simp only [PS, ev3, stN_cast, upd_ne h01.symm, upd_ne h02.symm, upd_ne h12.symm]
  refine st_congr fun x => st_congr fun y => st_congr fun z => ?_
  rw [upd_ne h02, upd_ne h01, upd_ne h12, upd_self, upd_self, upd_self, ← dig_shift]
  congr 1
  show Nat.mod (Nat.shiftRight (Nat.shiftRight (Nat.shiftRight X (16 * s0 * p x)) (16 * s1 * p y)) (16 * s2 * p z)) 65536 = Nat.mod (Nat.shiftRight (Nat.shiftRight (Nat.shiftRight X (16 * (s0 * p x))) (16 * (s1 * p y))) (16 * (s2 * p z))) 65536
  rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc]
theorem st_const (e c c' : Nat) (r : Int) : st e c (fun _ => r) = st e c' fun _ => r := rfl
theorem one3_eq (e0 e1 e2 : Nat) (f : Nat → Nat) : ((one3 e0 e1 e2 : Nat) : Int) = PS [e0, e1, e2] (fun _ => 1) f := by
  simp only [PS, one3, stN_cast]
  rw [st_const e0 0 (f e0)]
  refine st_congr fun x => ?_
  rw [st_const e1 0 (upd f e0 x e1)]
  exact st_congr fun y => st_const _ _ _ _

theorem perm3 {α : Type} (a b c : α) : [b, a, c].Perm [a, b, c] ∧ [a, c, b].Perm [a, b, c] ∧ [c, b, a].Perm [a, b, c] ∧ [b, c, a].Perm [a, b, c] ∧ [c, a, b].Perm [a, b, c] := by
  have h1 : [b, a, c].Perm [a, b, c] := .swap a b [c]
  have h2 : [a, c, b].Perm [a, b, c] := .cons a (.swap b c [])
  have h3 : [c, a, b].Perm [a, b, c] := (List.Perm.swap a c [b]).trans h2
  have h4 : [b, c, a].Perm [a, b, c] := (List.Perm.cons b (.swap a c [])).trans h1
  have h5 : [c, b, a].Perm [a, b, c] := (List.Perm.swap b c [a]).trans h4
  exact ⟨h1, h2, h5, h4, h3⟩

/-- `pv` packs the entries of the table -/
theorem pv_dig (p : Nat → Nat) (X e0 e1 e2 : Nat) (h01 : e0 ≠ e1) (h02 : e0 ≠ e2) (h12 : e1 ≠ e2) (f : Nat → Nat) :
    ((pv p X e0 e1 e2 (f e0) (f e1) (f e2) : Nat) : Int) = PS [e0, e1, e2] (fun f => (dig X (9 * p (f e0) + 3 * p (f e1) + p (f e2)) : Int)) f := by
  have h10 := h01.symm
  have h20 := h02.symm
  have h21 := h12.symm
  have key : ∀ (L : List Nat) (F : (Nat → Nat) → Int), L.Perm [e0, e1, e2] → L.Nodup → (∀ f, F f = (dig X (9 * p (f e0) + 3 * p (f e1) + p (f e2)) : Int)) →
      PS L F f = PS [e0, e1, e2] (fun f => (dig X (9 * p (f e0) + 3 * p (f e1) + p (f e2)) : Int)) f := by
    intro L F hp hn hF
    rw [PS_perm hp hn, PS_congr hF]
  have P := perm3 e0 e1 e2
  unfold pv
  cases Nat.blt e0 e1 <;> cases Nat.blt e1 e2 <;> cases Nat.blt e0 e2 <;> simp only [Bool.cond_true, Bool.cond_false]
  all_goals first
    | exact (ev3_eq p X e0 9 e1 3 e2 1 h01 h02 h12 f).trans (key _ _ (List.Perm.refl _) (by simp [*]) (by intro f; congr 2; omega))
    | exact (ev3_eq p X e1 3 e0 9 e2 1 h10 h12 h02 f).trans (key _ _ P.1 (by simp [*]) (by intro f; congr 2; omega))
    | exact (ev3_eq p X e0 9 e2 1 e1 3 h02 h01 h21 f).trans (key _ _ P.2.1 (by simp [*]) (by intro f; congr 2; omega))
    | exact (ev3_eq p X e2 1 e1 3 e0 9 h21 h20 h10 f).trans (key _ _ P.2.2.1 (by simp [*]) (by intro f; congr 2; omega))
    | exact (ev3_eq p X e1 3 e2 1 e0 9 h12 h10 h20 f).trans (key _ _ P.2.2.2.1 (by simp [*]) (by intro f; congr 2; omega))
    | exact (ev3_eq p X e2 1 e0 9 e1 3 h20 h21 h01 f).trans (key _ _ P.2.2.2.2 (by simp [*]) (by intro f; congr 2; omega))
/-- the packed values `vl` -/
def pvZ (p : Nat → Nat) (X e0 e1 e2 a0 a1 a2 : Nat) : Int := (pv p X e0 e1 e2 a0 a1 a2 : Int) - 16384 * (one3 e0 e1 e2 : Int)
theorem pv_eq (p : Nat → Nat) (X e0 e1 e2 : Nat) (h01 : e0 ≠ e1) (h02 : e0 ≠ e2) (h12 : e1 ≠ e2) (f : Nat → Nat) :
    pvZ p X e0 e1 e2 (f e0) (f e1) (f e2) = PS [e0, e1, e2] (fun f => vl p X (f e0) (f e1) (f e2)) f := by
  have h1 := PS_add [e0, e1, e2] (fun f => (dig X (9 * p (f e0) + 3 * p (f e1) + p (f e2)) : Int)) (fun _ => (-16384) * 1) f
  rw [PS_smul (-16384) [e0, e1, e2] (fun _ => 1) f, ← one3_eq, ← pv_dig p X e0 e1 e2 h01 h02 h12] at h1
  have h2 : (fun f : Nat → Nat => vl p X (f e0) (f e1) (f e2)) = fun f => (dig X (9 * p (f e0) + 3 * p (f e1) + p (f e2)) : Int) + (-16384) * 1 := by
    funext f
    show (dig X (9 * p (f e0) + 3 * p (f e1) + p (f e2)) : Int) - 16384 = _
    omega
  rw [h2, h1]
  unfold pvZ; omega

/-- the difference `fA - fB` -/
theorem fA_fB (T : List (List Nat)) (p : Nat → Nat) (g g' e3 e4 e5 e6 e7 e8 a3 a4 a5 a6 a7 a8 : Nat) :
    (fA T p g g' e3 e4 e5 e6 e7 e8 a3 a4 a5 a6 a7 a8 : Int) - (fB T p g g' e3 e4 e5 e6 e7 e8 a3 a4 a5 a6 a7 a8 : Int) =
      lsum (fun R => pvZ p (ent R g) e3 e4 e5 a3 a4 a5 * pvZ p (ent R g') e6 e7 e8 a6 a7 a8) T := by
  show (((nsum (fun R => pv p (ent R g) e3 e4 e5 a3 a4 a5 * pv p (ent R g') e6 e7 e8 a6 a7 a8) T + nsum (fun _ => 1) T * 268435456 * (one3 e3 e4 e5 * one3 e6 e7 e8) : Nat)) : Int) -
    ((16384 * (nsum (fun R => pv p (ent R g) e3 e4 e5 a3 a4 a5) T * one3 e6 e7 e8 + one3 e3 e4 e5 * nsum (fun R => pv p (ent R g') e6 e7 e8 a6 a7 a8) T) : Nat) : Int) = _
  simp only [Int.natCast_add, Int.natCast_mul, nsum_cast, pvZ]
  generalize (one3 e3 e4 e5 : Int) = o
  generalize (one3 e6 e7 e8 : Int) = o'
  induction T with
  | nil => simp [lsum]
  | cons R T ih =>
    simp only [lsum]
    rw [← ih]
    generalize lsum (fun R => (pv p (ent R g) e3 e4 e5 a3 a4 a5 : Int) * (pv p (ent R g') e6 e7 e8 a6 a7 a8 : Int)) T = s1
    generalize lsum (fun R => (pv p (ent R g) e3 e4 e5 a3 a4 a5 : Int)) T = s2
    generalize lsum (fun R => (pv p (ent R g') e6 e7 e8 a6 a7 a8 : Int)) T = s3
    generalize lsum (fun _ => ((1 : Nat) : Int)) T = s4
    generalize (pv p (ent R g) e3 e4 e5 a3 a4 a5 : Int) = u
    generalize (pv p (ent R g') e6 e7 e8 a6 a7 a8 : Int) = u'
    grind

theorem indep3 (e0 e1 e2 : Nat) (L : List Nat) (h0 : e0 ∉ L) (h1 : e1 ∉ L) (h2 : e2 ∉ L) (F : Nat → Nat → Nat → Int) : Indep L fun f => F (f e0) (f e1) (f e2) := by
  intro f e x he
  have k0 : e0 ≠ e := fun c => h0 (c ▸ he)
  have k1 : e1 ≠ e := fun c => h1 (c ▸ he)
  have k2 : e2 ≠ e := fun c => h2 (c ▸ he)
  simp only [upd_ne k0, upd_ne k1, upd_ne k2]

/-- the products of two values with disjoint variables -/
theorem pv_mul (p : Nat → Nat) (R : List Nat) (g g' e3 e4 e5 e6 e7 e8 : Nat) (hn : [e3, e4, e5, e6, e7, e8].Nodup) (f : Nat → Nat) :
    PS [e3, e4, e5, e6, e7, e8] (fun f => vl p (ent R g) (f e3) (f e4) (f e5) * vl p (ent R g') (f e6) (f e7) (f e8)) f =
      pvZ p (ent R g) e3 e4 e5 (f e3) (f e4) (f e5) * pvZ p (ent R g') e6 e7 e8 (f e6) (f e7) (f e8) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false, not_false_eq_true, List.nodup_nil, and_true] at hn
  obtain ⟨⟨a1, a2, a3, a4, a5⟩, ⟨b1, b2, b3, b4⟩, ⟨c1, c2, c3⟩, ⟨d1, d2⟩, e1⟩ := hn
  have h := PS_mul [e3, e4, e5] [e6, e7, e8] (fun f => vl p (ent R g) (f e3) (f e4) (f e5)) (fun f => vl p (ent R g') (f e6) (f e7) (f e8)) f
    (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he ⊢; omega)
    (indep3 e3 e4 e5 _ (by simp [*]) (by simp [*]) (by simp [*]) fun a b c => vl p (ent R g) a b c)
    (indep3 e6 e7 e8 _ (by simp; omega) (by simp; omega) (by simp; omega) fun a b c => vl p (ent R g') a b c)
  rw [pv_eq p _ e3 e4 e5 a1 a2 b1 f, pv_eq p _ e6 e7 e8 d1 d2 e1 f]
  exact h

/-- three variables in front; the inner sum may use the values `v` of the other variables -/
theorem PS_three (e0 e1 e2 : Nat) (h01 : e0 ≠ e1) (h02 : e0 ≠ e2) (h12 : e1 ≠ e2) (L : List Nat) (h0 : e0 ∉ L) (h1 : e1 ∉ L) (h2 : e2 ∉ L) (v : Nat → Nat)
    (F : Nat → Nat → Nat → (Nat → Nat) → Int) (K : Nat → Nat → Nat → Int) (hK : ∀ c0 c1 c2 f, (∀ e, e ∈ L → f e = v e) → PS L (F c0 c1 c2) f = K c0 c1 c2) :
    PS (e0 :: e1 :: e2 :: L) (fun g => F (g e0) (g e1) (g e2) g) v = st e0 (v e0) fun c0 => st e1 (v e1) fun c1 => st e2 (v e2) fun c2 => K c0 c1 c2 := by
  simp only [PS, upd_ne h01.symm, upd_ne h02.symm, upd_ne h12.symm]
  refine st_congr fun x => st_congr fun y => st_congr fun z => ?_
  rw [PS_fix e0 L (fun c g => F c (g e1) (g e2) g) _ h0, PS_fix e1 L (fun c g => F _ c (g e2) g) _ h1, PS_fix e2 L (fun c g => F _ _ c g) _ h2,
    upd_ne h02, upd_ne h01, upd_ne h12, upd_self, upd_self, upd_self]
  apply hK
  intro e he
  have k0 : e ≠ e0 := fun c => h0 (c ▸ he)
  have k1 : e ≠ e1 := fun c => h1 (c ▸ he)
  have k2 : e ≠ e2 := fun c => h2 (c ▸ he)
  rw [upd_ne k2, upd_ne k1, upd_ne k0]

theorem st_sub (e c : Nat) (g h : Nat → Int) : st e c (fun x => g x - h x) = st e c g - st e c h := by
  have h1 := st_add e c g fun x => (-1) * h x
  rw [st_smul] at h1
  have h2 : (fun x => g x - h x) = fun x => g x + (-1) * h x := by funext x; omega
  rw [h2, h1]; omega

section
variable (v : Nat → Nat) (hv : ∀ e, v e < 3)
include hv
theorem fr6_eq (e3 e4 e5 e6 e7 e8 : Nat) (k : Nat → Nat → Nat → Nat → Nat → Nat → Nat) : fr6 v e3 e4 e5 e6 e7 e8 k = k (v e3) (v e4) (v e5) (v e6) (v e7) (v e8) := by
  unfold fr6
  simp only [frc_eq (hv _)]
/-- the packed values of `t1` -/
theorem M1_eq (x0 x1 x2 y z z' e0 e1 e2 e3 e4 e5 e6 e7 e8 : Nat) (hp : (down 9).Perm [e0, e1, e2, e3, e4, e5, e6, e7, e8]) :
    (M1 fA x0 x1 x2 y z z' e0 e1 e2 e3 e4 e5 e6 e7 e8 v : Int) - (M1 fB x0 x1 x2 y z z' e0 e1 e2 e3 e4 e5 e6 e7 e8 v : Int) =
      PS (down 9) (fun f => t1 x0 x1 x2 y (f e0) (f e1) (f e2) z (f e3) (f e4) (f e5) z' (f e6) (f e7) (f e8)) v := by
  have h9 : (down 9).Nodup := by decide
  have hn := hp.nodup_iff.1 h9
  rw [PS_perm hp h9]
  have hn' := hn
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false] at hn'
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8⟩, ⟨b2, b3, b4, b5, b6, b7, b8⟩, ⟨c3, c4, c5, c6, c7, c8⟩, -⟩ := hn'
  have hn6 : [e3, e4, e5, e6, e7, e8].Nodup := (List.nodup_cons.1 (List.nodup_cons.1 (List.nodup_cons.1 hn).2).2).2
  unfold M1 t1
  cases (cyc x0 x1 x2 && cyc x2 y x0)
  · exact (PS_zero _ _).symm
  · simp only [Bool.cond_true, frc_eq (hv _), fr6_eq v hv, stN_cast, ← st_sub, fA_fB]
    symm
    refine (PS_three e0 e1 e2 a1 a2 b2 [e3, e4, e5, e6, e7, e8] (by simp [*]) (by simp [*]) (by simp [*]) v
      (fun c0 c1 c2 f => lsum (fun R => vl (prm c0 c1 c2) (ent R (gap1 x0 x1 x2 y z)) (f e3) (f e4) (f e5) * vl (prm c0 c1 c2) (ent R (gap1 x0 x1 x2 y z')) (f e6) (f e7) (f e8)) (tb c0 c1 c2))
      (fun c0 c1 c2 => lsum (fun R => pvZ (prm c0 c1 c2) (ent R (gap1 x0 x1 x2 y z)) e3 e4 e5 (v e3) (v e4) (v e5) * pvZ (prm c0 c1 c2) (ent R (gap1 x0 x1 x2 y z')) e6 e7 e8 (v e6) (v e7) (v e8)) (tb c0 c1 c2)) ?_)
    intro c0 c1 c2 f hf
    rw [PS_lsum [e3, e4, e5, e6, e7, e8] (fun R f => vl (prm c0 c1 c2) (ent R (gap1 x0 x1 x2 y z)) (f e3) (f e4) (f e5) * vl (prm c0 c1 c2) (ent R (gap1 x0 x1 x2 y z')) (f e6) (f e7) (f e8)),
      ← hf e3 (by simp), ← hf e4 (by simp), ← hf e5 (by simp), ← hf e6 (by simp), ← hf e7 (by simp), ← hf e8 (by simp)]
    exact lsum_ext (fun R => pv_mul _ _ _ _ _ _ _ _ _ _ hn6 f) _

/-- the packed values of `t3` -/
theorem M3_eq (x y a b a' b' e0 e1 e2 e3 e4 e5 e6 e7 e8 : Nat) (hp : (down 9).Perm [e2, e1, e0, e3, e4, e5, e6, e7, e8]) :
    (M3 fA x y a b a' b' e0 e1 e2 e3 e4 e5 e6 e7 e8 v : Int) - (M3 fB x y a b a' b' e0 e1 e2 e3 e4 e5 e6 e7 e8 v : Int) =
      PS (down 9) (fun f => t3 x y (f e0) a b (f e3) (f e4) (f e5) a' b' (f e6) (f e7) (f e8)) v := by
  have h9 : (down 9).Nodup := by decide
  have hn := hp.nodup_iff.1 h9
  rw [PS_perm hp h9]
  have hn' := hn
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false] at hn'
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8⟩, ⟨b2, b3, b4, b5, b6, b7, b8⟩, ⟨c3, c4, c5, c6, c7, c8⟩, -⟩ := hn'
  have hn6 : [e3, e4, e5, e6, e7, e8].Nodup := (List.nodup_cons.1 (List.nodup_cons.1 (List.nodup_cons.1 hn).2).2).2
  unfold M3 t3
  simp only [frc_eq (hv _), fr6_eq v hv, stN_cast, ← st_sub, fA_fB]
  symm
  refine (PS_three e2 e1 e0 a1 a2 b2 [e3, e4, e5, e6, e7, e8] (by simp [*]) (by simp [*]) (by simp [*]) v
    (fun _ _ t f => lsum (fun R => vl (prm t t t) (ent R (gap3 x y a b)) (f e3) (f e4) (f e5) * vl (prm t t t) (ent R (gap3 x y a' b')) (f e6) (f e7) (f e8)) tab3)
    (fun _ _ t => lsum (fun R => pvZ (prm t t t) (ent R (gap3 x y a b)) e3 e4 e5 (v e3) (v e4) (v e5) * pvZ (prm t t t) (ent R (gap3 x y a' b')) e6 e7 e8 (v e6) (v e7) (v e8)) tab3) ?_).trans rfl
  intro _ _ t f hf
  rw [PS_lsum [e3, e4, e5, e6, e7, e8] (fun R f => vl (prm t t t) (ent R (gap3 x y a b)) (f e3) (f e4) (f e5) * vl (prm t t t) (ent R (gap3 x y a' b')) (f e6) (f e7) (f e8)),
    ← hf e3 (by simp), ← hf e4 (by simp), ← hf e5 (by simp), ← hf e6 (by simp), ← hf e7 (by simp), ← hf e8 (by simp)]
  exact lsum_ext (fun R => pv_mul _ _ _ _ _ _ _ _ _ _ hn6 f) _
end

theorem PS_oneL (K : (Nat → Nat) → Int) (r : Nat) : ∀ (L : List Nat) (f : Nat → Nat), (∀ g, (∀ e, e ∉ L → g e = f e) → K g = r) → PS L K f = oneL L r
  | [], f, h => h f fun _ _ => rfl
  | e :: L, f, h => by
    simp only [PS, oneL, stN_cast]
    rw [st_const e 0 (f e)]
    refine st_congr fun x => PS_oneL K r L _ fun g hg => h g fun e' he' => ?_
    rw [hg e' fun c => he' (List.mem_cons_of_mem _ c)]
    exact upd_ne (fun c => he' (by simp [c])) f x
/-- the packed values of `t0` -/
theorem M0_eq (v : Nat → Nat) (hv : ∀ e, v e < 3) (x y u w e e' : Nat) (hn : e ≠ e') (hp : (down 9).Perm (((down 9).filter fun i => !(Nat.beq i e || Nat.beq i e')) ++ [e, e'])) :
    (M0 x y u w e e' v : Int) = PS (down 9) (fun f => t0 x y u w (f e) (f e')) v := by
  have h9 : (down 9).Nodup := by decide
  rw [PS_perm hp h9, PS_append]
  unfold M0 t0
  cases (cyc x u y != cyc x w y)
  · simp only [Bool.false_and, Bool.cond_false]
    rw [PS_congr (fun f => PS_zero [e, e'] f), PS_zero]; rfl
  · simp only [Bool.true_and, Bool.cond_true, frc_eq (hv _)]
    symm
    apply PS_oneL
    intro g hg
    have he : e ∉ (down 9).filter fun i => !(Nat.beq i e || Nat.beq i e') := by
      intro h
      have := (List.mem_filter.1 h).2
      simp [Nat.beq_refl] at this
    have he' : e' ∉ (down 9).filter fun i => !(Nat.beq i e || Nat.beq i e') := by
      intro h
      have := (List.mem_filter.1 h).2
      simp [Nat.beq_refl] at this
    simp only [PS, stN_cast, upd_ne hn.symm, hg e he, hg e' he']
    refine st_congr fun a => st_congr fun b => ?_
    rw [upd_ne hn, upd_self, upd_self]
    cases Nat.beq a b <;> rfl
end BookCrossing.Flag
