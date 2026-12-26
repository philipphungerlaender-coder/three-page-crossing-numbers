import BookCrossing.Flag.Packed
/-! The numbers `M1` and `M2` have the values of the terms `t1` and `t2` as digits. -/
namespace BookCrossing.Flag
open BookCrossing BookCrossing.Num

theorem sdK_eq (s p : Nat) : ∀ L, sdK s p L = sd s p L
  | [] => rfl
  | c :: L => by
    show (bif Nat.beq c p then sdK s p L else c) = _
    rw [sdK_eq s p L]; rfl
theorem eqK_eq (p : Nat) : ∀ L, eqK p L = eqp p L
  | [] => rfl
  | c :: L => by
    show (bif Nat.beq c p then eqK p L else false) = _
    rw [eqK_eq p L]
    show _ = (Nat.beq c p && eqp p L)
    cases Nat.beq c p <;> rfl
theorem sd_lt (s p : Nat) : ∀ L : List Nat, (∀ c, c ∈ L → c < 3) → sd s p L < 3
  | [], _ => Nat.mod_lt _ (by decide)
  | c :: L, h => by
    show (bif Nat.beq c p then sd s p L else c) < 3
    cases Nat.beq c p
    · exact h c (List.mem_cons_self)
    · exact sd_lt s p L fun d hd => h d (List.mem_cons_of_mem _ hd)
theorem gap5_lt (o : Bool) (r0 r1 r2 r3 r4 z : Nat) : gap5 o r0 r1 r2 r3 r4 z < 5 := by
  unfold gap5
  cases cy o r0 z r1 <;> cases cy o r1 z r2 <;> cases cy o r2 z r3 <;> cases cy o r3 z r4 <;> decide
theorem st_congr3 {e c : Nat} {g h : Nat → Int} (hc : c < 3) (H : ∀ x, x < 3 → g x = h x) : st e c g = st e c h := by
  unfold st
  cases Nat.blt e 8
  · exact H c hc
  · simp only [Bool.cond_true]; rw [H 0 (by decide), H 1 (by decide), H 2 (by decide)]
/-- one variable in front; the inner sum may use the values `v` of the variables in `M` -/
theorem PS_front3 (e : Nat) (L M : List Nat) (hL : e ∉ L) (hM : e ∉ M) (v : Nat → Nat) (hv : ∀ e, v e < 3) (F : Nat → (Nat → Nat) → Int) (K : Nat → Int)
    (hK : ∀ c, c < 3 → ∀ f, (∀ i, i ∈ M → f i = v i) → PS L (F c) f = K c) :
    ∀ f, (∀ i, i ∈ e :: M → f i = v i) → PS (e :: L) (fun g => F (g e) g) f = st e (v e) K := by
  intro f hf
  simp only [PS]
  rw [hf e (List.mem_cons_self)]
  refine st_congr3 (hv e) fun x hx => ?_
  rw [PS_fix e L F _ hL, upd_self]
  apply hK x hx
  intro i hi
  have : i ≠ e := fun c => hM (c ▸ hi)
  rw [upd_ne this]
  exact hf i (List.mem_cons_of_mem _ hi)

section
variable (v : Nat → Nat) (hv : ∀ e, v e < 3)
include hv
/-- the packed values of `t1` -/
theorem M1_eq (T : List (List (List (List Nat)))) (hT : ∀ i j, (gl [] (gl [] T i) j).length ≤ 1024) (S : List Step) (o : Bool) (r0 r1 r2 r3 r4 z z' e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 : Nat)
    (hS : okSched 6 [e11, e10, e9, e8, e7, e6] S = true) (hp : (down 12).Perm [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11]) :
    ((M1 S (T.map fun l => l.map gt3) o r0 r1 r2 r3 r4 z z' e0 e1 e2 e3 e4 e5 v : Nat) : Int) =
      PS (down 12) (fun f => t1 T o r0 r1 r2 r3 r4 (f e0) (f e1) (f e2) (f e3) (f e4) (f e5) z (f e6) (f e7) (f e8) z' (f e9) (f e10) (f e11) + bif srt o r0 r1 r2 r3 r4 then 2 * (Kg : Int) else 0) v := by
  have h12 : (down 12).Nodup := by decide
  have hn := hp.nodup_iff.1 h12
  rw [PS_perm hp h12]
  obtain ⟨n0, hn⟩ := List.nodup_cons.1 hn
  obtain ⟨n1, hn⟩ := List.nodup_cons.1 hn
  obtain ⟨n2, hn⟩ := List.nodup_cons.1 hn
  obtain ⟨n3', hn⟩ := List.nodup_cons.1 hn
  obtain ⟨n4, hn⟩ := List.nodup_cons.1 hn
  obtain ⟨n5, hn⟩ := List.nodup_cons.1 hn
  have hG : ∀ i j, ix [] (ix [] (T.map fun l => l.map gt3) i) j = gt3 (gl [] (gl [] T i) j) := by
    intro i j
    rw [ix_eq, ix_eq]
    have h1 : gl [] (T.map fun l => l.map gt3) i = (gl [] T i).map gt3 := gl_map (fun l => List.map gt3 l) [] T i
    have h2 : gl [] ((gl [] T i).map gt3) j = gt3 (gl [] (gl [] T i) j) := gl_map gt3 [] _ j
    rw [h1, h2]
  unfold M1 t1
  cases srt o r0 r1 r2 r3 r4
  · exact (PS_zero _ _).symm
  · simp only [Bool.cond_true, frc_eq (hv _), stN_cast]
    symm
    let Φ : Nat → Nat → Nat → Nat → Nat → Nat → (Nat → Nat) → Int := fun c0 c1 c2 c3 c4 c5 f =>
      sq3 (tb6 T (ren 1 c0 [c1, c2, c3, c4, c5] c1) (ren 1 c0 [c1, c2, c3, c4, c5] c2) (ren 1 c0 [c1, c2, c3, c4, c5] c3) (ren 1 c0 [c1, c2, c3, c4, c5] c4) (ren 1 c0 [c1, c2, c3, c4, c5] c5))
        (ren 1 c0 [c1, c2, c3, c4, c5]) (gap5 o r0 r1 r2 r3 r4 z) (f e6) (f e7) (f e8) (gap5 o r0 r1 r2 r3 r4 z') (f e9) (f e10) (f e11)
      + sq3 (sel (eqp c0 [c1, c2, c3, c4, c5]) (tb6 T 0 0 0 0 0)) (ren 2 c0 []) (gap5 o r0 r1 r2 r3 r4 z) (f e6) (f e7) (f e8) (gap5 o r0 r1 r2 r3 r4 z') (f e9) (f e10) (f e11) + 2 * (Kg : Int)
    refine PS_front3 e0 _ _ n0 n0 v hv (fun c0 f => Φ c0 (f e1) (f e2) (f e3) (f e4) (f e5) f) _ ?_ v fun _ _ => rfl
    intro c0 h0
    refine PS_front3 e1 _ _ n1 n1 v hv (fun c1 f => Φ c0 c1 (f e2) (f e3) (f e4) (f e5) f) _ ?_
    intro c1 h1
    refine PS_front3 e2 _ _ n2 n2 v hv (fun c2 f => Φ c0 c1 c2 (f e3) (f e4) (f e5) f) _ ?_
    intro c2 h2
    refine PS_front3 e3 _ _ n3' n3' v hv (fun c3 f => Φ c0 c1 c2 c3 (f e4) (f e5) f) _ ?_
    intro c3 h3
    refine PS_front3 e4 _ _ n4 n4 v hv (fun c4 f => Φ c0 c1 c2 c3 c4 (f e5) f) _ ?_
    intro c4 h4
    refine PS_front3 e5 _ _ n5 n5 v hv (fun c5 f => Φ c0 c1 c2 c3 c4 c5 f) _ ?_
    intro c5 h5 f hf
    have hb : sdK 1 c0 [c1, c2, c3, c4, c5] < 3 := by
      rw [sdK_eq]; apply sd_lt
      intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl <;> assumption
    rw [frc_eq hb, addN_cast, hG, hG, sdK_eq, eqK_eq]
    rw [PS_base (R := fun i => i ∈ [e6, e7, e8, e9, e10, e11]) (F := Φ c0 c1 c2 c3 c4 c5) (fun f f' h => by
      simp only [Φ]
      rw [h e6 (by simp), h e7 (by simp), h e8 (by simp), h e9 (by simp), h e10 (by simp), h e11 (by simp)]) _ f v fun i hi => Or.inr (hf i hi)]
    have hg := gap5_lt o r0 r1 r2 r3 r4
    have k1 := bl_int3 hv hS hn (hT (n3 0 (ren 1 c0 [c1, c2, c3, c4, c5] c1) (ren 1 c0 [c1, c2, c3, c4, c5] c2)) (n3 (ren 1 c0 [c1, c2, c3, c4, c5] c3) (ren 1 c0 [c1, c2, c3, c4, c5] c4) (ren 1 c0 [c1, c2, c3, c4, c5] c5)))
      c0 (sd 1 c0 [c1, c2, c3, c4, c5]) (hg z) (hg z')
    have k2 : ((bif eqp c0 [c1, c2, c3, c4, c5] then bl S v kb3 c0 (Nat.mod (Nat.add c0 2) 3) (gt3 (gl [] (gl [] T 0) 0)) (gap5 o r0 r1 r2 r3 r4 z) (gap5 o r0 r1 r2 r3 r4 z') else run S nid v kb3 : Nat) : Int) =
        PS [e6, e7, e8, e9, e10, e11] (fun f => sq3 (sel (eqp c0 [c1, c2, c3, c4, c5]) (tb6 T 0 0 0 0 0)) (ren 2 c0 []) (gap5 o r0 r1 r2 r3 r4 z) (f e6) (f e7) (f e8) (gap5 o r0 r1 r2 r3 r4 z') (f e9) (f e10) (f e11) + Kg) v := by
      cases eqp c0 [c1, c2, c3, c4, c5]
      · unfold kb3
        rw [Bool.cond_false, kb_int hv hS hn (fun j => by simp only [elt]; ac_rfl)]
        exact PS_congr (fun f => (Int.zero_add _).symm) _ _
      · exact bl_int3 hv hS hn (hT 0 0) c0 (Nat.mod (Nat.add c0 2) 3) (hg z) (hg z')
    refine Eq.trans ?_ (congr (congrArg (fun a b : Int => a + b) k1.symm) k2.symm)
    rw [← PS_add]
    refine PS_congr (fun f => ?_) _ _
    simp only [Φ, tb6, ren]
    omega
/-- the packed values of `t2` -/
theorem M2_eq (T : List (List (List Nat))) (hT : ∀ i, (gl [] T i).length ≤ 1024) (S : List Step) (o : Bool) (r0 r1 r2 r3 r4 z z' e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 : Nat)
    (hS : okSched 8 [e11, e10, e9, e8, e7, e6, e5, e4] S = true) (hp : (down 12).Perm [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11]) :
    ((M2 S (T.map gt4) o r0 r1 r2 r3 r4 z z' e0 e1 e2 e3 v : Nat) : Int) =
      PS (down 12) (fun f => t2 T o r0 r1 r2 r3 r4 (f e0) (f e1) (f e2) (f e3) z (f e4) (f e5) (f e6) (f e7) z' (f e8) (f e9) (f e10) (f e11) + bif srt o r0 r1 r2 r3 r4 then 2 * (Kg : Int) else 0) v := by
  have h12 : (down 12).Nodup := by decide
  have hn := hp.nodup_iff.1 h12
  rw [PS_perm hp h12]
  obtain ⟨n0, hn⟩ := List.nodup_cons.1 hn
  obtain ⟨n1, hn⟩ := List.nodup_cons.1 hn
  obtain ⟨n2, hn⟩ := List.nodup_cons.1 hn
  obtain ⟨n3', hn⟩ := List.nodup_cons.1 hn
  have hG : ∀ i, ix [] (T.map gt4) i = gt4 (gl [] T i) := by
    intro i
    rw [ix_eq]
    exact gl_map gt4 [] T i
  unfold M2 t2
  cases srt o r0 r1 r2 r3 r4
  · exact (PS_zero _ _).symm
  · simp only [Bool.cond_true, frc_eq (hv _), stN_cast]
    symm
    let Φ : Nat → Nat → Nat → Nat → (Nat → Nat) → Int := fun c0 c1 c2 c3 f =>
      sq4 (tb4 T (ren 1 c0 [c1, c2, c3] c1) (ren 1 c0 [c1, c2, c3] c2) (ren 1 c0 [c1, c2, c3] c3))
        (ren 1 c0 [c1, c2, c3]) (gap5 o r0 r1 r2 r3 r4 z) (f e4) (f e5) (f e6) (f e7) (gap5 o r0 r1 r2 r3 r4 z') (f e8) (f e9) (f e10) (f e11)
      + sq4 (sel (eqp c0 [c1, c2, c3]) (tb4 T 0 0 0)) (ren 2 c0 []) (gap5 o r0 r1 r2 r3 r4 z) (f e4) (f e5) (f e6) (f e7) (gap5 o r0 r1 r2 r3 r4 z') (f e8) (f e9) (f e10) (f e11) + 2 * (Kg : Int)
    refine PS_front3 e0 _ _ n0 n0 v hv (fun c0 f => Φ c0 (f e1) (f e2) (f e3) f) _ ?_ v fun _ _ => rfl
    intro c0 h0
    refine PS_front3 e1 _ _ n1 n1 v hv (fun c1 f => Φ c0 c1 (f e2) (f e3) f) _ ?_
    intro c1 h1
    refine PS_front3 e2 _ _ n2 n2 v hv (fun c2 f => Φ c0 c1 c2 (f e3) f) _ ?_
    intro c2 h2
    refine PS_front3 e3 _ _ n3' n3' v hv (fun c3 f => Φ c0 c1 c2 c3 f) _ ?_
    intro c3 h3 f hf
    have hb : sdK 1 c0 [c1, c2, c3] < 3 := by
      rw [sdK_eq]; apply sd_lt
      intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl <;> assumption
    rw [frc_eq hb, addN_cast, hG, hG, sdK_eq, eqK_eq]
    rw [PS_base (R := fun i => i ∈ [e4, e5, e6, e7, e8, e9, e10, e11]) (F := Φ c0 c1 c2 c3) (fun f f' h => by
      simp only [Φ]
      rw [h e4 (by simp), h e5 (by simp), h e6 (by simp), h e7 (by simp), h e8 (by simp), h e9 (by simp), h e10 (by simp), h e11 (by simp)]) _ f v fun i hi => Or.inr (hf i hi)]
    have hg := gap5_lt o r0 r1 r2 r3 r4
    have k1 := bl_int4 hv hS hn (hT (n3 (ren 1 c0 [c1, c2, c3] c1) (ren 1 c0 [c1, c2, c3] c2) (ren 1 c0 [c1, c2, c3] c3)))
      c0 (sd 1 c0 [c1, c2, c3]) (hg z) (hg z')
    have k2 : ((bif eqp c0 [c1, c2, c3] then bl S v kb4 c0 (Nat.mod (Nat.add c0 2) 3) (gt4 (gl [] T 0)) (gap5 o r0 r1 r2 r3 r4 z) (gap5 o r0 r1 r2 r3 r4 z') else run S nid v kb4 : Nat) : Int) =
        PS [e4, e5, e6, e7, e8, e9, e10, e11] (fun f => sq4 (sel (eqp c0 [c1, c2, c3]) (tb4 T 0 0 0)) (ren 2 c0 []) (gap5 o r0 r1 r2 r3 r4 z) (f e4) (f e5) (f e6) (f e7) (gap5 o r0 r1 r2 r3 r4 z') (f e8) (f e9) (f e10) (f e11) + Kg) v := by
      cases eqp c0 [c1, c2, c3]
      · unfold kb4
        rw [Bool.cond_false, kb_int hv hS hn (fun j => by simp only [elt]; ac_rfl)]
        exact PS_congr (fun f => (Int.zero_add _).symm) _ _
      · exact bl_int4 hv hS hn (hT 0) c0 (Nat.mod (Nat.add c0 2) 3) (hg z) (hg z')
    refine Eq.trans ?_ (congr (congrArg (fun a b : Int => a + b) k1.symm) k2.symm)
    rw [← PS_add]
    refine PS_congr (fun f => ?_) _ _
    simp only [Φ, tb4, ren]
    omega
end
end BookCrossing.Flag
