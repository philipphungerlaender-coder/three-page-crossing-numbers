import BookCrossing.Flag.Values
/-! The number `M3` has the sum of the values of `t3` for both directions as digits. -/
namespace BookCrossing.Flag
open BookCrossing BookCrossing.Num

/-! ## The tables for both directions -/
def eSame : List Nat := [0, 1, 2, 3, 4, 5, 6, 7]
def eRef : List Nat := [0, 1, 3, 2, 4, 5, 7, 6]
theorem same_ok : okSched 8 eSame sSame = true := by decide +kernel
theorem ref_ok : okSched 8 eRef sRef = true := by decide +kernel
theorem down8 (j : Nat) : elt j (down 8) = elt j eSame ∧ elt j (down 8) = elt j eRef := by
  constructor
  · show elt j [7, 6, 5, 4, 3, 2, 1, 0] = elt j [0, 1, 2, 3, 4, 5, 6, 7]
    simp only [elt]; ac_rfl
  · show elt j [7, 6, 5, 4, 3, 2, 1, 0] = elt j [0, 1, 3, 2, 4, 5, 7, 6]
    simp only [elt]; ac_rfl
/-- the base values do not matter if all variables run through all pages -/
theorem PS_down8 {F : (Nat → Nat) → Int} (hF : ∀ f f' : Nat → Nat, (∀ i, i < 8 → f i = f' i) → F f = F f') (f f' : Nat → Nat) : PS (down 8) F f = PS (down 8) F f' :=
  PS_base (R := fun i => i < 8) hF _ f f' fun i hi => Or.inl ⟨by
    have := elt_down 8 i
    rw [blt_true.2 hi] at this
    exact elt_mem.1 this, hi⟩
section
variable {T : List (List Nat)} (hT : T.length ≤ 1024) (g g' : Nat)
include hT
theorem gram4_run {es : List Nat} {S : List Step} (hS : okSched 8 es S = true) (he : ∀ j, elt j (down 8) = elt j es) {q : Nat → Nat} (hq : ∀ a, a < 3 → q a < 3) :
    ((run S q zero (gram4 T g g') : Nat) : Int) = PS (down 8) (fun f => sq4 T q g (f (es.getD 7 0)) (f (es.getD 6 0)) (f (es.getD 5 0)) (f (es.getD 4 0))
      g' (f (es.getD 3 0)) (f (es.getD 2 0)) (f (es.getD 1 0)) (f (es.getD 0 0)) + Kg) zero :=
  run_intZ hS (down_nodup 8) he (D := fun u => sq4 T nid g (u 7) (u 6) (u 5) (u 4) g' (u 3) (u 2) (u 1) (u 0) + Kg) (fun u => (sq4_K hT _ _ _ _ _ _ _ _ _ _ _).1)
    (fun u => by have := (sq4_K hT nid g (u 7) (u 6) (u 5) (u 4) g' (u 3) (u 2) (u 1) (u 0)).2; rw [Kg_int] at *; omega)
    (fun u u' hu => by simp only [hu 0 (by decide), hu 1 (by decide), hu 2 (by decide), hu 3 (by decide), hu 4 (by decide), hu 5 (by decide), hu 6 (by decide), hu 7 (by decide)])
    hq (fun _ => show 0 < 3 by decide) (gram4_int hT g g' zero)
noncomputable def FA (T : List (List Nat)) (g g' : Nat) (u : Nat → Nat) : Int :=
  ((sq4 T nid g (u 7) (u 6) (u 5) (u 4) g' (u 3) (u 2) (u 1) (u 0) + Kg) + (sq4 T (pk 0 2 1) g (u 7) (u 6) (u 5) (u 4) g' (u 3) (u 2) (u 1) (u 0) + Kg))
    + ((sq4 T nid (rfl12 g) (u 6) (u 7) (u 5) (u 4) (rfl12 g') (u 2) (u 3) (u 1) (u 0) + Kg) + (sq4 T (pk 0 2 1) (rfl12 g) (u 6) (u 7) (u 5) (u 4) (rfl12 g') (u 2) (u 3) (u 1) (u 0) + Kg))
noncomputable def FB (T : List (List Nat)) (g g' : Nat) (u : Nat → Nat) : Int :=
  ((sq4 T nid g (u 7) (u 6) (u 5) (u 4) g' (u 3) (u 2) (u 1) (u 0) + Kg) + (sq4 T (pk 1 0 2) (rfl12 g) (u 6) (u 7) (u 5) (u 4) (rfl12 g') (u 2) (u 3) (u 1) (u 0) + Kg)) + 2 * (Kg : Int)
omit hT in
theorem FA_dep {u u' : Nat → Nat} (hu : ∀ i, i < 8 → u i = u' i) : FA T g g' u = FA T g g' u' := by
  unfold FA; simp only [hu 0 (by decide), hu 1 (by decide), hu 2 (by decide), hu 3 (by decide), hu 4 (by decide), hu 5 (by decide), hu 6 (by decide), hu 7 (by decide)]
omit hT in
theorem FB_dep {u u' : Nat → Nat} (hu : ∀ i, i < 8 → u i = u' i) : FB T g g' u = FB T g g' u' := by
  unfold FB; simp only [hu 0 (by decide), hu 1 (by decide), hu 2 (by decide), hu 3 (by decide), hu 4 (by decide), hu 5 (by decide), hu 6 (by decide), hu 7 (by decide)]
theorem FA_K (u : Nat → Nat) : 0 ≤ FA T g g' u ∧ FA T g g' u < 281474976710656 := by
  have h1 := sq4_K hT nid g (u 7) (u 6) (u 5) (u 4) g' (u 3) (u 2) (u 1) (u 0)
  have h2 := sq4_K hT (pk 0 2 1) g (u 7) (u 6) (u 5) (u 4) g' (u 3) (u 2) (u 1) (u 0)
  have h3 := sq4_K hT nid (rfl12 g) (u 6) (u 7) (u 5) (u 4) (rfl12 g') (u 2) (u 3) (u 1) (u 0)
  have h4 := sq4_K hT (pk 0 2 1) (rfl12 g) (u 6) (u 7) (u 5) (u 4) (rfl12 g') (u 2) (u 3) (u 1) (u 0)
  unfold FA
  rw [Kg_int] at *; omega
theorem FB_K (u : Nat → Nat) : 0 ≤ FB T g g' u ∧ FB T g g' u < 281474976710656 := by
  have h1 := sq4_K hT nid g (u 7) (u 6) (u 5) (u 4) g' (u 3) (u 2) (u 1) (u 0)
  have h3 := sq4_K hT (pk 1 0 2) (rfl12 g) (u 6) (u 7) (u 5) (u 4) (rfl12 g') (u 2) (u 3) (u 1) (u 0)
  unfold FB
  rw [Kg_int] at *; omega
theorem symA_int (f : Nat → Nat) : ((symA T g g' : Nat) : Int) = PS (down 8) (FA T g g') f := by
  have q1 : ∀ a, a < 3 → pk 0 2 1 a < 3 := fun a _ => pk_lt (by decide) (by decide) (by decide) a
  rw [PS_down8 (fun _ _ => FA_dep g g') f zero]
  unfold symA
  rw [addN_cast, addN_cast, addN_cast, gram4_int hT g g' zero, gram4_run hT g g' same_ok (fun j => (down8 j).1) q1,
    gram4_run hT (rfl12 g) (rfl12 g') ref_ok (fun j => (down8 j).2) (q := nid) (fun _ h => h), gram4_run hT (rfl12 g) (rfl12 g') ref_ok (fun j => (down8 j).2) q1, ← PS_add, ← PS_add, ← PS_add]
  exact PS_congr (fun _ => rfl) _ _
theorem symB_int (f : Nat → Nat) : ((symB T g g' : Nat) : Int) = PS (down 8) (FB T g g') f := by
  have q1 : ∀ a, a < 3 → pk 1 0 2 a < 3 := fun a _ => pk_lt (by decide) (by decide) (by decide) a
  have h1 : ((Nat.mul (Nat.mul 2 Kg) (ones 48 8) : Nat) : Int) = PS (down 8) (fun _ => 2 * (Kg : Int)) zero := by
    have h2 := pack_eq_PS 8 (fun _ => 1) (Nat.le_refl 8)
    rw [pack_ones] at h2
    rw [mulN_cast, h2, PS_const (2 * (Kg : Int)) (down 8) zero]; rfl
  rw [PS_down8 (fun _ _ => FB_dep g g') f zero]
  unfold symB
  rw [addN_cast, addN_cast, h1, gram4_int hT g g' zero, gram4_run hT (rfl12 g) (rfl12 g') ref_ok (fun j => (down8 j).2) q1, ← PS_add, ← PS_add]
  exact PS_congr (fun _ => rfl) _ _
end

/-! ## The term with one root in the first part and two roots in the second part -/
theorem bk_gen {v : Nat → Nat} (hv : ∀ e, v e < 3) {S : List Step} {e0 e1 e2 e3 e4 e5 e6 e7 : Nat} (h : okSched 8 [e7, e6, e5, e4, e3, e2, e1, e0] S = true) (hL : [e0, e1, e2, e3, e4, e5, e6, e7].Nodup)
    {F : (Nat → Nat) → Int} (hF : ∀ u, 0 ≤ F u ∧ F u < 281474976710656) (hd : ∀ u u' : Nat → Nat, (∀ i, i < 8 → u i = u' i) → F u = F u') (a b : Nat) {B : List (List Nat)} {g g' : Nat}
    (hB : ((ix 0 (ix [] B g) g' : Nat) : Int) = PS (down 8) F v) :
    ((bk S v a b B g g' : Nat) : Int) = PS [e0, e1, e2, e3, e4, e5, e6, e7] (fun f => F (fun k => pk (rn a b 0) (rn a b 1) (rn a b 2) (f ([e7, e6, e5, e4, e3, e2, e1, e0].getD k 0)))) v := by
  unfold bk
  rw [frc3 a b fun p0 p1 p2 => run S (pk p0 p1 p2) v (ix 0 (ix [] B g) g')]
  exact run_intZ h hL (fun j => by simp only [elt]; ac_rfl) (fun u => (hF u).1) (fun u => (hF u).2) hd (fun x _ => pk_lt (rn_lt _ _ _) (rn_lt _ _ _) (rn_lt _ _ _) x) hv hB
theorem nmA : ∀ c, c < 3 → ∀ x, x < 3 → rn c (Nat.mod (Nat.add c 2) 3) x = pk 0 2 1 (rn c (Nat.mod (Nat.add c 1) 3) x) := by decide +kernel
theorem nmB : ∀ c0, c0 < 3 → ∀ c1, c1 < 3 → c1 ≠ c0 → ∀ x, x < 3 → rn c1 c0 x = pk 1 0 2 (rn c0 c1 x) := by decide +kernel
theorem cy_rev (r0 r1 r2 : Nat) : cy true r0 r2 r1 = cy false r0 r1 r2 := by
  show cyc r1 r2 r0 = cyc r0 r1 r2
  unfold cyc; ac_rfl
theorem gap33_lt (o : Bool) (r0 r1 r2 a b : Nat) : gap33 o r0 r1 r2 a b < 12 := by
  unfold gap33 gap3
  generalize cy o (pre3 o r0 r1 r2 a) a b = t
  cases cy o r0 a r1 <;> cases cy o r1 a r2 <;> cases cy o r0 b r1 <;> cases cy o r1 b r2 <;> cases t <;> decide
theorem rn_self (a b : Nat) : rn a b a = 0 := by unfold rn; rw [Nat.beq_refl]; rfl
theorem rn_snd {a b : Nat} (h : b ≠ a) : rn a b b = 1 := by unfold rn; rw [beq_ne h, Nat.beq_refl]; rfl

theorem M3_eq (v : Nat → Nat) (hv : ∀ e, v e < 3) (T : List (List (List Nat))) (hT : ∀ i, (gl [] T i).length ≤ 1024) (S : List Step) (r0 r1 r2 u z u' z' e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 : Nat)
    (hS : okSched 8 [e11, e10, e9, e8, e7, e6, e5, e4] S = true) (hp : (down 12).Perm [e2, e3, e0, e1, e4, e5, e6, e7, e8, e9, e10, e11])
    (hr : cy false r0 r1 r2 = true → gap33 true r0 r2 r1 u z = rfl12 (gap33 false r0 r1 r2 u z) ∧ gap33 true r0 r2 r1 u' z' = rfl12 (gap33 false r0 r1 r2 u' z')) :
    ((M3 S (tab (symA (gl [] T 0)) gap_12) (tab (symB (gl [] T 1)) gap_12) r0 r1 r2 u z u' z' e0 e1 e2 e3 v : Nat) : Int) =
      PS (down 12) (fun f => (t3 T false r0 r1 r2 (f e0) (f e1) u z (f e4) (f e5) (f e6) (f e7) u' z' (f e8) (f e9) (f e10) (f e11)
        + t3 T true r0 r2 r1 (f e1) (f e0) u z (f e5) (f e4) (f e6) (f e7) u' z' (f e9) (f e8) (f e10) (f e11)) + bif cy false r0 r1 r2 then 4 * (Kg : Int) else 0) v := by
  have h12 : (down 12).Nodup := by decide
  have hn := hp.nodup_iff.1 h12
  rw [PS_perm hp h12]
  obtain ⟨n0, hn⟩ := List.nodup_cons.1 hn
  obtain ⟨n1, hn⟩ := List.nodup_cons.1 hn
  obtain ⟨n2, hn⟩ := List.nodup_cons.1 hn
  obtain ⟨n3', hn⟩ := List.nodup_cons.1 hn
  unfold M3 t3
  rw [cy_rev]
  cases hc : cy false r0 r1 r2
  · exact (PS_zero _ _).symm
  · obtain ⟨hr1, hr2⟩ := hr hc
    rw [hr1, hr2]
    have hg1 := gap33_lt false r0 r1 r2 u z
    have hg2 := gap33_lt false r0 r1 r2 u' z'
    generalize gap33 false r0 r1 r2 u z = g at *
    generalize gap33 false r0 r1 r2 u' z' = g' at *
    simp only [Bool.cond_true, frc_eq (hv _), stN_cast]
    symm
    rw [st_const e3 0 (v e3), st_const e2 0 (v e2)]
    let Φ : Nat → Nat → (Nat → Nat) → Int := fun c0 c1 f =>
      ((sq4 (tb2 T (ren 1 c0 [c1] c1)) (ren 1 c0 [c1]) g (f e4) (f e5) (f e6) (f e7) g' (f e8) (f e9) (f e10) (f e11)
          + sq4 (sel (eqp c0 [c1]) (tb2 T 0)) (ren 2 c0 []) g (f e4) (f e5) (f e6) (f e7) g' (f e8) (f e9) (f e10) (f e11))
        + (sq4 (tb2 T (ren 1 c1 [c0] c0)) (ren 1 c1 [c0]) (rfl12 g) (f e5) (f e4) (f e6) (f e7) (rfl12 g') (f e9) (f e8) (f e10) (f e11)
          + sq4 (sel (eqp c1 [c0]) (tb2 T 0)) (ren 2 c1 []) (rfl12 g) (f e5) (f e4) (f e6) (f e7) (rfl12 g') (f e9) (f e8) (f e10) (f e11))) + 4 * (Kg : Int)
    refine PS_front3 e2 _ _ n0 n0 v hv (fun _ f => Φ (f e0) (f e1) f) _ ?_ v fun _ _ => rfl
    intro _ _
    refine PS_front3 e3 _ _ n1 n1 v hv (fun _ f => Φ (f e0) (f e1) f) _ ?_
    intro _ _
    refine PS_front3 e0 _ _ n2 n2 v hv (fun c0 f => Φ c0 (f e1) f) _ ?_
    intro c0 h0
    refine PS_front3 e1 _ _ n3' n3' v hv (fun c1 f => Φ c0 c1 f) _ ?_
    intro c1 h1 f hf
    rw [PS_base (R := fun i => i ∈ [e4, e5, e6, e7, e8, e9, e10, e11]) (F := Φ c0 c1) (fun f f' h => by
      simp only [Φ]
      rw [h e4 (by simp), h e5 (by simp), h e6 (by simp), h e7 (by simp), h e8 (by simp), h e9 (by simp), h e10 (by simp), h e11 (by simp)]) _ f v fun i hi => Or.inr (hf i hi)]
    by_cases c : c1 = c0
    · subst c
      rw [Nat.beq_refl, Bool.cond_true]
      rw [bk_gen hv hS hn (FA_K (hT 0) g g') (fun _ _ => FA_dep g g') c1 (Nat.mod (Nat.add c1 1) 3) (by rw [tab12_get _ hg1 hg2]; exact symA_int (hT 0) g g' v)]
      refine PS_congr3 _ (fun f hf => ?_) v hv
      have s1 : ren 1 c1 [c1] = rn c1 (Nat.mod (Nat.add c1 1) 3) := by
        unfold ren
        show rn c1 (bif Nat.beq c1 c1 then sd 1 c1 [] else c1) = _
        rw [Nat.beq_refl]; rfl
      have s2 : eqp c1 [c1] = true := by
        show (Nat.beq c1 c1 && true) = true
        rw [Nat.beq_refl]; rfl
      have s3 : ren 2 c1 [] = rn c1 (Nat.mod (Nat.add c1 2) 3) := rfl
      simp only [Φ, s1, s2, s3, rn_self, sel, Bool.cond_true, tb2]
      show _ = FA (gl [] T 0) g g' _
      unfold FA
      simp only [List.getD_cons_zero, List.getD_cons_succ, pk_eq (rn c1 (Nat.mod (Nat.add c1 1) 3)) (hf _)]
      rw [← sq4_nid _ (rn c1 (Nat.mod (Nat.add c1 2) 3)), ← sq4_nid _ (rn c1 (Nat.mod (Nat.add c1 2) 3))]
      simp only [nmA c1 h1 _ (hf _)]
      rw [← sq4_nid _ (rn c1 (Nat.mod (Nat.add c1 1) 3)), ← sq4_nid _ (rn c1 (Nat.mod (Nat.add c1 1) 3)), ← sq4_nid _ (pk 0 2 1), ← sq4_nid _ (pk 0 2 1)]
      omega
    · have c' : ¬ c0 = c1 := fun e => c e.symm
      rw [beq_ne c', Bool.cond_false]
      rw [bk_gen hv hS hn (FB_K (hT 1) g g') (fun _ _ => FB_dep g g') c0 c1 (by rw [tab12_get _ hg1 hg2]; exact symB_int (hT 1) g g' v)]
      refine PS_congr3 _ (fun f hf => ?_) v hv
      have s1 : ren 1 c0 [c1] = rn c0 c1 := by
        unfold ren
        show rn c0 (bif Nat.beq c1 c0 then sd 1 c0 [] else c1) = _
        rw [beq_ne c]; rfl
      have s1' : ren 1 c1 [c0] = rn c1 c0 := by
        unfold ren
        show rn c1 (bif Nat.beq c0 c1 then sd 1 c1 [] else c0) = _
        rw [beq_ne c']; rfl
      have s2 : eqp c0 [c1] = false := by
        show (Nat.beq c1 c0 && true) = false
        rw [beq_ne c]; rfl
      have s2' : eqp c1 [c0] = false := by
        show (Nat.beq c0 c1 && true) = false
        rw [beq_ne c']; rfl
      have z4 : ∀ (p : Nat → Nat) (g a b c d g' a' b' c' d' : Nat), sq4 [] p g a b c d g' a' b' c' d' = 0 := fun _ _ _ _ _ _ _ _ _ _ _ => rfl
      simp only [Φ, s1, s1', s2, s2', rn_snd c, rn_snd c', sel, Bool.cond_false, tb2, z4]
      show _ = FB (gl [] T 1) g g' _
      unfold FB
      simp only [List.getD_cons_zero, List.getD_cons_succ, pk_eq (rn c0 c1) (hf _)]
      rw [← sq4_nid _ (rn c1 c0)]
      simp only [nmB c0 h0 c1 h1 c _ (hf _)]
      rw [← sq4_nid _ (rn c0 c1), ← sq4_nid _ (pk 1 0 2)]
      omega
end BookCrossing.Flag
