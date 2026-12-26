import BookCrossing.Flag.EvalSound
/-! The packed values of the product of two terms that compare the pages of two edges. -/
namespace BookCrossing.Flag
open BookCrossing BookCrossing.Num

/-- the variables `e` and `e'` have the same value, and `d` and `d'` have the same value -/
def MM (e e' d d' : Nat) (v : Nat → Nat) : Nat :=
  frc (v e) fun a => frc (v e') fun a' => frc (v d) fun b => frc (v d') fun b' =>
    oneL ((down 12).filter fun i => !((Nat.beq i e || Nat.beq i e') || (Nat.beq i d || Nat.beq i d')))
      (stN e a fun s => stN e' a' fun s' => stN d b fun t => stN d' b' fun t' => bif Nat.beq s s' && Nat.beq t t' then 1 else 0)
/-- the packed values of the product of two `t0` that only compare pages -/
theorem MM_eq (v : Nat → Nat) (hv : ∀ e, v e < 3) (e e' d d' : Nat) (hn : [e, e', d, d'].Nodup)
    (hp : (down 12).Perm (((down 12).filter fun i => !((Nat.beq i e || Nat.beq i e') || (Nat.beq i d || Nat.beq i d'))) ++ [e, e', d, d'])) :
    (MM e e' d d' v : Int) = PS (down 12) (fun f => t0 0 2 1 3 (f e) (f e') * t0 0 2 1 3 (f d) (f d')) v := by
  have h12 : (down 12).Nodup := by decide
  rw [PS_perm hp h12, PS_append]
  unfold MM
  simp only [frc_eq (hv _)]
  symm
  apply PS_oneL
  intro g hg
  have hx : ∀ x, x ∈ [e, e', d, d'] → g x = v x := by
    intro x hx
    refine hg x fun h => ?_
    have h1 := (List.mem_filter.1 h).2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [Nat.beq_refl] at h1
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  obtain ⟨⟨n1, n2, n3⟩, ⟨n4, n5⟩, n6, -⟩ := hn
  simp only [PS, stN_cast, upd_ne (Ne.symm n1), upd_ne (Ne.symm n2), upd_ne (Ne.symm n3), upd_ne (Ne.symm n4), upd_ne (Ne.symm n5), upd_ne (Ne.symm n6), hx e (by simp), hx e' (by simp), hx d (by simp), hx d' (by simp)]
  refine st_congr fun a => st_congr fun b => st_congr fun s => st_congr fun t => ?_
  simp only [upd_self, upd_ne n1, upd_ne n2, upd_ne n3, upd_ne n4, upd_ne n5, upd_ne n6]
  have h0 : ∀ p q : Nat, t0 0 2 1 3 p q = if p = q then 1 else 0 := by
    intro p q
    show (bif (cyc 0 1 2 != cyc 0 3 2) && Nat.beq p q then (1 : Int) else 0) = _
    have hc : (cyc 0 1 2 != cyc 0 3 2) = true := by decide
    rw [hc, Bool.true_and]
    cases h : Nat.beq p q
    · have : p ≠ q := fun e => by rw [e, Nat.beq_refl] at h; cases h
      simp [this]
    · simp [Nat.eq_of_beq_eq_true h]
  rw [h0, h0]
  cases h1 : Nat.beq a b
  · have : a ≠ b := fun e => by rw [e, Nat.beq_refl] at h1; cases h1
    simp [this]
  · cases h2 : Nat.beq s t
    · have : s ≠ t := fun e => by rw [e, Nat.beq_refl] at h2; cases h2
      simp [this]
    · simp [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2]
end BookCrossing.Flag
