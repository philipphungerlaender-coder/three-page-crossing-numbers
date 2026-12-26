import BookCrossing.Flag.Eval
/-! The numbers computed by the kernel have the values of the terms as digits. -/
namespace BookCrossing.Flag
open BookCrossing BookCrossing.Num

theorem stN_cast (e c : Nat) (g : Nat → Nat) : ((stN e c g : Nat) : Int) = st e c fun x => (g x : Int) := by
  unfold stN st
  cases Nat.blt e 8
  · rfl
  · simp only [Bool.cond_true, jo_eq, Int.natCast_add, Int.natCast_mul]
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
theorem st_const (e c c' : Nat) (r : Int) : st e c (fun _ => r) = st e c' fun _ => r := rfl
theorem st_sub (e c : Nat) (g h : Nat → Int) : st e c (fun x => g x - h x) = st e c g - st e c h := by
  have h1 := st_add e c g fun x => (-1) * h x
  rw [st_smul] at h1
  have h2 : (fun x => g x - h x) = fun x => g x + (-1) * h x := by funext x; omega
  rw [h2, h1]; omega

theorem one3_eq (e0 e1 e2 : Nat) (f : Nat → Nat) : ((one3 e0 e1 e2 : Nat) : Int) = PS [e0, e1, e2] (fun _ => 1) f := by
  simp only [PS, one3, stN_cast]
  rw [st_const e0 0 (f e0)]
  refine st_congr fun x => ?_
  rw [st_const e1 0 (upd f e0 x e1)]
  exact st_congr fun y => st_const _ _ _ _
theorem one4_eq (e0 e1 e2 e3 : Nat) (f : Nat → Nat) : ((one4 e0 e1 e2 e3 : Nat) : Int) = PS [e0, e1, e2, e3] (fun _ => 1) f := by
  show ((stN e0 0 fun _ => one3 e1 e2 e3 : Nat) : Int) = st e0 (f e0) fun x => PS [e1, e2, e3] (fun _ => 1) (upd f e0 x)
  rw [stN_cast, st_const e0 0 (f e0)]
  exact st_congr fun x => one3_eq e1 e2 e3 _

theorem pv3_dig (p : Nat → Nat) (X e0 e1 e2 : Nat) (h01 : e0 ≠ e1) (h02 : e0 ≠ e2) (h12 : e1 ≠ e2) (f : Nat → Nat) :
    ((pv3 p X e0 e1 e2 (f e0) (f e1) (f e2) : Nat) : Int) = PS [e0, e1, e2] (fun f => (dig X (n3 (p (f e0)) (p (f e1)) (p (f e2))) : Int)) f := by
  simp only [PS, pv3, stN_cast, upd_ne h01.symm, upd_ne h02.symm, upd_ne h12.symm]
  refine st_congr fun x => st_congr fun y => st_congr fun z => ?_
  rw [upd_ne h02, upd_ne h01, upd_ne h12, upd_self, upd_self, upd_self]
theorem pv4_dig (p : Nat → Nat) (X e0 e1 e2 e3 : Nat) (h01 : e0 ≠ e1) (h02 : e0 ≠ e2) (h03 : e0 ≠ e3) (h12 : e1 ≠ e2) (h13 : e1 ≠ e3) (h23 : e2 ≠ e3) (f : Nat → Nat) :
    ((pv4 p X e0 e1 e2 e3 (f e0) (f e1) (f e2) (f e3) : Nat) : Int) = PS [e0, e1, e2, e3] (fun f => (dig X (Nat.add (Nat.mul 27 (p (f e0))) (n3 (p (f e1)) (p (f e2)) (p (f e3)))) : Int)) f := by
  simp only [PS, pv4, stN_cast, upd_ne h01.symm, upd_ne h02.symm, upd_ne h03.symm, upd_ne h12.symm, upd_ne h13.symm, upd_ne h23.symm]
  refine st_congr fun x => st_congr fun y => st_congr fun z => st_congr fun w => ?_
  rw [upd_ne h03, upd_ne h02, upd_ne h01, upd_ne h13, upd_ne h12, upd_ne h23, upd_self, upd_self, upd_self, upd_self]
/-- the packed values `v3` and `v4` -/
def pvZ3 (p : Nat → Nat) (X e0 e1 e2 a0 a1 a2 : Nat) : Int := (pv3 p X e0 e1 e2 a0 a1 a2 : Int) - 32768 * (one3 e0 e1 e2 : Int)
def pvZ4 (p : Nat → Nat) (X e0 e1 e2 e3 a0 a1 a2 a3 : Nat) : Int := (pv4 p X e0 e1 e2 e3 a0 a1 a2 a3 : Int) - 32768 * (one4 e0 e1 e2 e3 : Int)
theorem PS_off (L : List Nat) (K : (Nat → Nat) → Int) (f : Nat → Nat) : PS L (fun f => K f - 32768) f = PS L K f - 32768 * PS L (fun _ => 1) f := by
  have h1 := PS_add L K (fun _ => (-32768) * 1) f
  rw [PS_smul (-32768) L (fun _ => 1) f] at h1
  have h2 : (fun f => K f - 32768) = fun f => K f + (-32768) * 1 := by funext f; omega
  rw [h2, h1]; omega
theorem pv3_eq (p : Nat → Nat) (X e0 e1 e2 : Nat) (h01 : e0 ≠ e1) (h02 : e0 ≠ e2) (h12 : e1 ≠ e2) (f : Nat → Nat) :
    pvZ3 p X e0 e1 e2 (f e0) (f e1) (f e2) = PS [e0, e1, e2] (fun f => v3 p X (f e0) (f e1) (f e2)) f := by
  unfold pvZ3
  rw [pv3_dig p X e0 e1 e2 h01 h02 h12, one3_eq e0 e1 e2 f]
  exact (PS_off _ _ f).symm
theorem pv4_eq (p : Nat → Nat) (X e0 e1 e2 e3 : Nat) (h01 : e0 ≠ e1) (h02 : e0 ≠ e2) (h03 : e0 ≠ e3) (h12 : e1 ≠ e2) (h13 : e1 ≠ e3) (h23 : e2 ≠ e3) (f : Nat → Nat) :
    pvZ4 p X e0 e1 e2 e3 (f e0) (f e1) (f e2) (f e3) = PS [e0, e1, e2, e3] (fun f => v4 p X (f e0) (f e1) (f e2) (f e3)) f := by
  unfold pvZ4
  rw [pv4_dig p X e0 e1 e2 e3 h01 h02 h03 h12 h13 h23, one4_eq e0 e1 e2 e3 f]
  exact (PS_off _ _ f).symm

/-- the sum of the products of two shifted functions -/
theorem shifted (U U' : List Nat → Nat) (o o' : Nat) (T : List (List Nat)) :
    ((Nat.add (nsum (fun R => Nat.mul (U R) (U' R)) T) (Nat.mul (Nat.mul (nsum (fun _ => 1) T) 1073741824) (Nat.mul o o')) : Nat) : Int)
      - ((Nat.mul 32768 (Nat.add (Nat.mul (nsum U T) o') (Nat.mul o (nsum U' T))) : Nat) : Int) = lsum (fun R => ((U R : Int) - 32768 * (o : Int)) * ((U' R : Int) - 32768 * (o' : Int))) T := by
  show (((nsum (fun R => U R * U' R) T + nsum (fun _ => 1) T * 1073741824 * (o * o') : Nat)) : Int) - ((32768 * (nsum U T * o' + o * nsum U' T) : Nat) : Int) = _
  simp only [Int.natCast_add, Int.natCast_mul, nsum_cast]
  generalize (o : Int) = o
  generalize (o' : Int) = o'
  induction T with
  | nil => simp [lsum]
  | cons R T ih =>
    simp only [lsum]
    rw [← ih]
    generalize lsum (fun R => (U R : Int) * (U' R : Int)) T = s1
    generalize lsum (fun R => (U R : Int)) T = s2
    generalize lsum (fun R => (U' R : Int)) T = s3
    generalize lsum (fun _ => ((1 : Nat) : Int)) T = s4
    generalize (U R : Int) = u
    generalize (U' R : Int) = u'
    grind
theorem fA_fB3 (T : List (List Nat)) (p : Nat → Nat) (g g' e0 e1 e2 e3 e4 e5 a0 a1 a2 a3 a4 a5 : Nat) :
    (fA3 T p g g' e0 e1 e2 e3 e4 e5 a0 a1 a2 a3 a4 a5 : Int) - (fB3 T p g g' e0 e1 e2 e3 e4 e5 a0 a1 a2 a3 a4 a5 : Int) =
      lsum (fun R => pvZ3 p (ent R g) e0 e1 e2 a0 a1 a2 * pvZ3 p (ent R g') e3 e4 e5 a3 a4 a5) T :=
  shifted (fun R => pv3 p (ent R g) e0 e1 e2 a0 a1 a2) (fun R => pv3 p (ent R g') e3 e4 e5 a3 a4 a5) _ _ T
theorem fA_fB4 (T : List (List Nat)) (p : Nat → Nat) (g g' e0 e1 e2 e3 e4 e5 e6 e7 a0 a1 a2 a3 a4 a5 a6 a7 : Nat) :
    (fA4 T p g g' e0 e1 e2 e3 e4 e5 e6 e7 a0 a1 a2 a3 a4 a5 a6 a7 : Int) - (fB4 T p g g' e0 e1 e2 e3 e4 e5 e6 e7 a0 a1 a2 a3 a4 a5 a6 a7 : Int) =
      lsum (fun R => pvZ4 p (ent R g) e0 e1 e2 e3 a0 a1 a2 a3 * pvZ4 p (ent R g') e4 e5 e6 e7 a4 a5 a6 a7) T :=
  shifted (fun R => pv4 p (ent R g) e0 e1 e2 e3 a0 a1 a2 a3) (fun R => pv4 p (ent R g') e4 e5 e6 e7 a4 a5 a6 a7) _ _ T

theorem indep3 (e0 e1 e2 : Nat) (L : List Nat) (h0 : e0 ∉ L) (h1 : e1 ∉ L) (h2 : e2 ∉ L) (F : Nat → Nat → Nat → Int) : Indep L fun f => F (f e0) (f e1) (f e2) := by
  intro f e x he
  have k0 : e0 ≠ e := fun c => h0 (c ▸ he)
  have k1 : e1 ≠ e := fun c => h1 (c ▸ he)
  have k2 : e2 ≠ e := fun c => h2 (c ▸ he)
  simp only [upd_ne k0, upd_ne k1, upd_ne k2]
theorem indep4 (e0 e1 e2 e3 : Nat) (L : List Nat) (h0 : e0 ∉ L) (h1 : e1 ∉ L) (h2 : e2 ∉ L) (h3 : e3 ∉ L) (F : Nat → Nat → Nat → Nat → Int) :
    Indep L fun f => F (f e0) (f e1) (f e2) (f e3) := by
  intro f e x he
  have k0 : e0 ≠ e := fun c => h0 (c ▸ he)
  have k1 : e1 ≠ e := fun c => h1 (c ▸ he)
  have k2 : e2 ≠ e := fun c => h2 (c ▸ he)
  have k3 : e3 ≠ e := fun c => h3 (c ▸ he)
  simp only [upd_ne k0, upd_ne k1, upd_ne k2, upd_ne k3]

/-- the products of two values with disjoint variables -/
theorem pv3_mul (T : List (List Nat)) (p : Nat → Nat) (g g' e0 e1 e2 e3 e4 e5 : Nat) (hn : [e0, e1, e2, e3, e4, e5].Nodup) (f : Nat → Nat) :
    PS [e0, e1, e2, e3, e4, e5] (fun f => sq3 T p g (f e0) (f e1) (f e2) g' (f e3) (f e4) (f e5)) f =
      lsum (fun R => pvZ3 p (ent R g) e0 e1 e2 (f e0) (f e1) (f e2) * pvZ3 p (ent R g') e3 e4 e5 (f e3) (f e4) (f e5)) T := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false, not_false_eq_true, List.nodup_nil, and_true] at hn
  obtain ⟨⟨a1, a2, a3, a4, a5⟩, ⟨b1, b2, b3, b4⟩, ⟨c1, c2, c3⟩, ⟨d1, d2⟩, e1'⟩ := hn
  unfold sq3
  rw [PS_lsum [e0, e1, e2, e3, e4, e5] (fun R f => v3 p (ent R g) (f e0) (f e1) (f e2) * v3 p (ent R g') (f e3) (f e4) (f e5))]
  refine lsum_ext (fun R => ?_) T
  have h := PS_mul [e0, e1, e2] [e3, e4, e5] (fun f => v3 p (ent R g) (f e0) (f e1) (f e2)) (fun f => v3 p (ent R g') (f e3) (f e4) (f e5)) f
    (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he ⊢; omega)
    (indep3 e0 e1 e2 _ (by simp [*]) (by simp [*]) (by simp [*]) fun a b c => v3 p (ent R g) a b c)
    (indep3 e3 e4 e5 _ (by simp; omega) (by simp; omega) (by simp; omega) fun a b c => v3 p (ent R g') a b c)
  rw [pv3_eq p _ e0 e1 e2 a1 a2 b1 f, pv3_eq p _ e3 e4 e5 d1 d2 e1' f]
  exact h
theorem pv4_mul (T : List (List Nat)) (p : Nat → Nat) (g g' e0 e1 e2 e3 e4 e5 e6 e7 : Nat) (hn : [e0, e1, e2, e3, e4, e5, e6, e7].Nodup) (f : Nat → Nat) :
    PS [e0, e1, e2, e3, e4, e5, e6, e7] (fun f => sq4 T p g (f e0) (f e1) (f e2) (f e3) g' (f e4) (f e5) (f e6) (f e7)) f =
      lsum (fun R => pvZ4 p (ent R g) e0 e1 e2 e3 (f e0) (f e1) (f e2) (f e3) * pvZ4 p (ent R g') e4 e5 e6 e7 (f e4) (f e5) (f e6) (f e7)) T := by
  obtain ⟨h1, h2, h3⟩ := (List.nodup_append (l₁ := [e0, e1, e2, e3]) (l₂ := [e4, e5, e6, e7])).1 hn
  have d1 : ∀ e, e ∈ [e0, e1, e2, e3] → e ∉ [e4, e5, e6, e7] := fun e he he' => h3 e he e he' rfl
  have d2 : ∀ e, e ∈ [e4, e5, e6, e7] → e ∉ [e0, e1, e2, e3] := fun e he he' => h3 e he' e he rfl
  have key : ∀ (e0 e1 e2 e3 g : Nat), [e0, e1, e2, e3].Nodup → ∀ R, pvZ4 p (ent R g) e0 e1 e2 e3 (f e0) (f e1) (f e2) (f e3) = PS [e0, e1, e2, e3] (fun f => v4 p (ent R g) (f e0) (f e1) (f e2) (f e3)) f := by
    intro e0 e1 e2 e3 g hn R
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false, not_false_eq_true, List.nodup_nil, and_true] at hn
    exact pv4_eq p _ e0 e1 e2 e3 hn.1.1 hn.1.2.1 hn.1.2.2 hn.2.1.1 hn.2.1.2 hn.2.2 f
  unfold sq4
  rw [PS_lsum [e0, e1, e2, e3, e4, e5, e6, e7] (fun R f => v4 p (ent R g) (f e0) (f e1) (f e2) (f e3) * v4 p (ent R g') (f e4) (f e5) (f e6) (f e7))]
  refine lsum_ext (fun R => ?_) T
  rw [key e0 e1 e2 e3 g h1 R, key e4 e5 e6 e7 g' h2 R]
  exact PS_mul [e0, e1, e2, e3] [e4, e5, e6, e7] (fun f => v4 p (ent R g) (f e0) (f e1) (f e2) (f e3)) (fun f => v4 p (ent R g') (f e4) (f e5) (f e6) (f e7)) f d1
    (indep4 e0 e1 e2 e3 _ (d1 _ (by simp)) (d1 _ (by simp)) (d1 _ (by simp)) (d1 _ (by simp)) fun a b c d => v4 p (ent R g) a b c d)
    (indep4 e4 e5 e6 e7 _ (d2 _ (by simp)) (d2 _ (by simp)) (d2 _ (by simp)) (d2 _ (by simp)) fun a b c d => v4 p (ent R g') a b c d)

/-- one variable in front; the inner sum may use the values `v` of the variables in `M` -/
theorem PS_front (e : Nat) (L M : List Nat) (hL : e ∉ L) (hM : e ∉ M) (v : Nat → Nat) (F : Nat → (Nat → Nat) → Int) (K : Nat → Int)
    (hK : ∀ c f, (∀ i, i ∈ M → f i = v i) → PS L (F c) f = K c) :
    ∀ f, (∀ i, i ∈ e :: M → f i = v i) → PS (e :: L) (fun g => F (g e) g) f = st e (v e) K := by
  intro f hf
  simp only [PS]
  rw [hf e (List.mem_cons_self)]
  refine st_congr fun x => ?_
  rw [PS_fix e L F _ hL, upd_self]
  apply hK
  intro i hi
  have : i ≠ e := fun c => hM (c ▸ hi)
  rw [upd_ne this]
  exact hf i (List.mem_cons_of_mem _ hi)
theorem cast_add_sub (a b a' b' : Nat) : ((Nat.add a b : Nat) : Int) - ((Nat.add a' b' : Nat) : Int) = ((a : Int) - a') + ((b : Int) - b') := by
  show ((a + b : Nat) : Int) - ((a' + b' : Nat) : Int) = _
  rw [Int.natCast_add, Int.natCast_add]; omega

theorem PS_oneL (K : (Nat → Nat) → Int) (r : Nat) : ∀ (L : List Nat) (f : Nat → Nat), (∀ g, (∀ e, e ∉ L → g e = f e) → K g = r) → PS L K f = oneL L r
  | [], f, h => h f fun _ _ => rfl
  | e :: L, f, h => by
    simp only [PS, oneL, stN_cast]
    rw [st_const e 0 (f e)]
    refine st_congr fun x => PS_oneL K r L _ fun g hg => h g fun e' he' => ?_
    rw [hg e' fun c => he' (List.mem_cons_of_mem _ c)]
    exact upd_ne (fun c => he' (by simp [c])) f x
/-- the packed values of `t0` -/
theorem M0_eq (v : Nat → Nat) (hv : ∀ e, v e < 3) (x y u w e e' : Nat) (hn : e ≠ e') (hp : (down 12).Perm (((down 12).filter fun i => !(Nat.beq i e || Nat.beq i e')) ++ [e, e'])) :
    (M0 x y u w e e' v : Int) = PS (down 12) (fun f => t0 x y u w (f e) (f e')) v := by
  have h12 : (down 12).Nodup := by decide
  rw [PS_perm hp h12, PS_append]
  unfold M0 t0
  cases (cyc x u y != cyc x w y)
  · simp only [Bool.false_and, Bool.cond_false]
    rw [PS_congr (fun f => PS_zero [e, e'] f), PS_zero]; rfl
  · simp only [Bool.true_and, Bool.cond_true, frc_eq (hv _)]
    symm
    apply PS_oneL
    intro g hg
    have he : e ∉ (down 12).filter fun i => !(Nat.beq i e || Nat.beq i e') := by
      intro h
      have := (List.mem_filter.1 h).2
      simp [Nat.beq_refl] at this
    have he' : e' ∉ (down 12).filter fun i => !(Nat.beq i e || Nat.beq i e') := by
      intro h
      have := (List.mem_filter.1 h).2
      simp [Nat.beq_refl] at this
    simp only [PS, stN_cast, upd_ne hn.symm, hg e he, hg e' he']
    refine st_congr fun a => st_congr fun b => ?_
    rw [upd_ne hn, upd_self, upd_self]
    cases Nat.beq a b <;> rfl
end BookCrossing.Flag
