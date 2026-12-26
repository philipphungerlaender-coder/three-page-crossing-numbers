import BookCrossing.Stable.Groups
import BookCrossing.Stable.Total
/-!
# The terms of the local inequality, summed over the drawing
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

/-! ## Terms with equal vertices vanish -/
theorem psL_w : ∀ (j i g : Fin 3) (x y : Bool), (x = true → i.val = pl j.val 1) → (y = true → i.val = pl j.val 1) → psL j.val j.val i.val false false x y g.val = 0 := by decide +kernel
theorem psL_t : ∀ (j k g : Fin 3) (x y : Bool), (x = true → k = j) → (y = true → k = j) → psL j.val k.val (pl j.val 1) x y false false g.val = 0 := by decide +kernel
theorem psR_w : ∀ (j i g : Fin 3) (x y : Bool), (x = true → i.val = pl j.val 1) → (y = true → i.val = pl j.val 1) → psR j.val j.val i.val false false x y g.val = 0 := by decide +kernel
theorem psR_t : ∀ (j k g : Fin 3) (x y : Bool), (x = true → k = j) → (y = true → k = j) → psR j.val k.val (pl j.val 1) x y false false g.val = 0 := by decide +kernel
theorem psV_le : ∀ (j k i l g g' : Fin 3), psV j.val k.val i.val l.val g.val g'.val ≤ 1 := by decide +kernel
theorem psD_nonneg (jq jw ip it fwt fwp fqt : Nat) (iwt iwp iqt : Bool) : 0 ≤ psD jq jw ip it fwt fwp fqt iwt iwp iqt := by
  have h : ∀ p : Bool, 0 ≤ wh p 2 := by intro p; cases p <;> decide
  unfold psD
  have h1 := h (!Nat.beq fwt 0)
  have h2 := h iwt
  have h3 := h (!Nat.beq it ip && !Nat.beq fqt 0)
  have h4 := h (!Nat.beq jw jq && !Nat.beq fwp 0)
  have h5 := h iwp
  have h6 := h iqt
  omega

section
variable {n m : Nat} {J : Fin n → Nat} {I : Fin m → Nat} {f : Fin n → Fin m → Nat} {Lb : Fin n → Fin n → Bool} {La : Fin m → Fin m → Bool} (Iv : Fin n → Fin m → Bool)
/-- the terms of the edge `q p` -/
def PS (J : Fin n → Nat) (I : Fin m → Nat) (f : Fin n → Fin m → Nat) (Lb : Fin n → Fin n → Bool) (La : Fin m → Fin m → Bool) (q : Fin n) (p : Fin m) (w : Fin n) (t : Fin m) : Int :=
  psi (J q) (J w) (I p) (I t) (Lb w q) (Lb q w) (La t p) (La p t) (f q p) (f w t) (f w p) (f q t) (Iv q p) (Iv w t) (Iv w p) (Iv q t)
/-- the terms of a pair in the wrong order -/
def TV (J : Fin n → Nat) (I : Fin m → Nat) (f : Fin n → Fin m → Nat) (q : Fin n) (p : Fin m) : Int :=
  su fun w => su fun t => psV (J q) (J w) (I p) (I t) (f w p) (f q t) - psD (J q) (J w) (I p) (I t) (f w t) (f w p) (f q t) (Iv w t) (Iv w p) (Iv q t) - (bi (decide (q = w)) + bi (decide (p = t)))

theorem terms_le (hb : Ord J Lb) (ha : Ord I La) (hJ : ∀ v, J v < 3) (hI : ∀ s, I s < 3) (hf : ∀ v s, f v s < 3) (q : Fin n) (p : Fin m) (w : Fin n) (t : Fin m) :
    bi (OL J I f q p) * psL (J q) (J w) (I t) (Lb w q) (Lb q w) (La t p) (La p t) (f w t) + bi (OR J I f q p) * psR (J q) (J w) (I t) (Lb w q) (Lb q w) (La t p) (La p t) (f w t)
      + bi (Iv q p) * (psV (J q) (J w) (I p) (I t) (f w p) (f q t) - psD (J q) (J w) (I p) (I t) (f w t) (f w p) (f q t) (Iv w t) (Iv w p) (Iv q t) - (bi (decide (q = w)) + bi (decide (p = t))))
      ≤ ne q w * (ne p t * PS Iv J I f Lb La q p w t) := by
  have hV := psV_le ⟨J q, hJ q⟩ ⟨J w, hJ w⟩ ⟨I p, hI p⟩ ⟨I t, hI t⟩ ⟨f w p, hf w p⟩ ⟨f q t, hf q t⟩
  have hD := psD_nonneg (J q) (J w) (I p) (I t) (f w t) (f w p) (f q t) (Iv w t) (Iv w p) (Iv q t)
  have b1 := bi_nonneg (decide (q = w))
  have b2 := bi_nonneg (decide (p = t))
  have op : ∀ c, Nat.beq (I p) (pl (J q) 1) && Nat.beq (f q p) c = true → I p = pl (J q) 1 := fun c h => beq_iff.1 (Bool.and_eq_true_iff.1 h).1
  -- both vertices different from `q` and `p`
  have main : q ≠ w → p ≠ t → bi (OL J I f q p) * psL (J q) (J w) (I t) (Lb w q) (Lb q w) (La t p) (La p t) (f w t) + bi (OR J I f q p) * psR (J q) (J w) (I t) (Lb w q) (Lb q w) (La t p) (La p t) (f w t)
      + bi (Iv q p) * (psV (J q) (J w) (I p) (I t) (f w p) (f q t) - psD (J q) (J w) (I p) (I t) (f w t) (f w p) (f q t) (Iv w t) (Iv w p) (Iv q t) - (bi (decide (q = w)) + bi (decide (p = t))))
      ≤ ne q w * (ne p t * PS Iv J I f Lb La q p w t) := by
    intro h1 h2
    rw [ne_diff h1, ne_diff h2, bi_false (decide_eq_false h1), bi_false (decide_eq_false h2)]
    unfold PS psi
    rw [wh_bi, wh_bi, wh_bi]
    show _ ≤ 1 * (1 * (_ * bi (OL J I f q p) + _ * bi (OR J I f q p) + _))
    grind
  -- otherwise the right side is 0
  have rest : bi (Iv q p) * (psV (J q) (J w) (I p) (I t) (f w p) (f q t) - psD (J q) (J w) (I p) (I t) (f w t) (f w p) (f q t) (Iv w t) (Iv w p) (Iv q t) - 1) ≤ 0 := by
    have := bi_mul_le (p := Iv q p) (y := 0) fun _ => (by
      have hV : psV (J q) (J w) (I p) (I t) (f w p) (f q t) ≤ 1 := hV
      omega : psV (J q) (J w) (I p) (I t) (f w p) (f q t) - psD (J q) (J w) (I p) (I t) (f w t) (f w p) (f q t) (Iv w t) (Iv w p) (Iv q t) - 1 ≤ 0)
    rwa [Int.mul_zero] at this
  by_cases h1 : q = w
  · subst h1
    have z1 : bi (OL J I f q p) * psL (J q) (J q) (I t) (Lb q q) (Lb q q) (La t p) (La p t) (f q t) = 0 := by
      rw [bi_mul_congr (y := 0) fun r => ?_, Int.mul_zero]
      rw [hb.irr]
      exact psL_w ⟨J q, hJ q⟩ ⟨I t, hI t⟩ ⟨f q t, hf q t⟩ _ _ (fun g => (ha.grp _ _ g).trans (op 2 r)) (fun g => (ha.grp _ _ g).symm.trans (op 2 r))
    have z2 : bi (OR J I f q p) * psR (J q) (J q) (I t) (Lb q q) (Lb q q) (La t p) (La p t) (f q t) = 0 := by
      rw [bi_mul_congr (y := 0) fun r => ?_, Int.mul_zero]
      rw [hb.irr]
      exact psR_w ⟨J q, hJ q⟩ ⟨I t, hI t⟩ ⟨f q t, hf q t⟩ _ _ (fun g => (ha.grp _ _ g).trans (op 1 r)) (fun g => (ha.grp _ _ g).symm.trans (op 1 r))
    rw [z1, z2, ne_same, Int.zero_mul, bi_true (p := decide (q = q)) (decide_eq_true rfl)]
    have := Int.mul_nonneg (bi_nonneg (Iv q p)) b2
    grind
  · by_cases h2 : p = t
    · subst h2
      have z1 : bi (OL J I f q p) * psL (J q) (J w) (I p) (Lb w q) (Lb q w) (La p p) (La p p) (f w p) = 0 := by
        rw [bi_mul_congr (y := 0) fun r => ?_, Int.mul_zero]
        rw [ha.irr, op 2 r]
        exact psL_t ⟨J q, hJ q⟩ ⟨J w, hJ w⟩ ⟨f w p, hf w p⟩ _ _ (fun g => Fin.ext (hb.grp _ _ g)) (fun g => Fin.ext (hb.grp _ _ g).symm)
      have z2 : bi (OR J I f q p) * psR (J q) (J w) (I p) (Lb w q) (Lb q w) (La p p) (La p p) (f w p) = 0 := by
        rw [bi_mul_congr (y := 0) fun r => ?_, Int.mul_zero]
        rw [ha.irr, op 1 r]
        exact psR_t ⟨J q, hJ q⟩ ⟨J w, hJ w⟩ ⟨f w p, hf w p⟩ _ _ (fun g => Fin.ext (hb.grp _ _ g)) (fun g => Fin.ext (hb.grp _ _ g).symm)
      rw [z1, z2, ne_same, Int.zero_mul, Int.mul_zero, bi_true (p := decide (p = p)) (decide_eq_true rfl)]
      have := Int.mul_nonneg (bi_nonneg (Iv q p)) b1
      grind
    · exact main h1 h2

/-- lower bound for the sum of all terms that belong to single edges -/
theorem terms_sum (hb : Ord J Lb) (ha : Ord I La) (hJ : ∀ v, J v < 3) (hI : ∀ s, I s < 3) (hf : ∀ v s, f v s < 3) (hV : ∀ q p, Iv q p = true → 0 ≤ TV Iv J I f q p) :
    (su fun q => su fun p => bi (OL J I f q p) * (HL J I f Lb La q p - (su fun w => bi (Lb q w) * lam J I f w) - su fun t => bi (La p t) * sig J I f t)) +
      (su fun q => su fun p => bi (OR J I f q p) * (HR J I f Lb La q p - (su fun w => bi (Lb w q) * rho J I f w) - su fun t => bi (La t p) * mu J I f t)) ≤
      Q4 fun v w s t => ne v w * (ne s t * PS Iv J I f Lb La v s w t) := by
  rw [q4_mid, ← su_add]
  refine su_le fun q => ?_
  rw [← su_add]
  refine su_le fun p => ?_
  refine Int.le_trans ?_ (su_le fun w => su_le fun t => terms_le Iv hb ha hJ hI hf q p w t)
  rw [← sum_psL hb ha, ← sum_psR hb ha]
  have h := bi_mul_nonneg (hV q p)
  have e : ∀ w, (su fun t => bi (OL J I f q p) * psL (J q) (J w) (I t) (Lb w q) (Lb q w) (La t p) (La p t) (f w t) + bi (OR J I f q p) * psR (J q) (J w) (I t) (Lb w q) (Lb q w) (La t p) (La p t) (f w t)
      + bi (Iv q p) * (psV (J q) (J w) (I p) (I t) (f w p) (f q t) - psD (J q) (J w) (I p) (I t) (f w t) (f w p) (f q t) (Iv w t) (Iv w p) (Iv q t) - (bi (decide (q = w)) + bi (decide (p = t))))) =
      bi (OL J I f q p) * (su fun t => psL (J q) (J w) (I t) (Lb w q) (Lb q w) (La t p) (La p t) (f w t)) + bi (OR J I f q p) * (su fun t => psR (J q) (J w) (I t) (Lb w q) (Lb q w) (La t p) (La p t) (f w t))
      + bi (Iv q p) * (su fun t => psV (J q) (J w) (I p) (I t) (f w p) (f q t) - psD (J q) (J w) (I p) (I t) (f w t) (f w p) (f q t) (Iv w t) (Iv w p) (Iv q t) - (bi (decide (q = w)) + bi (decide (p = t)))) := by
    intro w
    rw [su_add, su_add, su_smul, su_smul, su_smul]
  rw [su_congr e, su_add, su_add, su_smul, su_smul, su_smul]
  unfold TV at h
  omega
end
end BookCrossing.Stable
