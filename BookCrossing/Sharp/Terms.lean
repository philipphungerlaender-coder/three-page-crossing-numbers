import BookCrossing.Sharp.Point
import BookCrossing.Full.Final
/-!
# The terms of the pairs in the wrong order
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

section
variable {n m : Nat} {J : Fin n → Nat} {I : Fin m → Nat} {f : Fin n → Fin m → Nat} {Lb : Fin n → Fin n → Bool} {La : Fin m → Fin m → Bool} (Iv : Fin n → Fin m → Bool)
/-- lower bound for the sum of all terms that belong to single edges, with the pairs in the wrong order -/
theorem terms_sum_full (hb : Ord J Lb) (ha : Ord I La) (hJ : ∀ v, J v < 3) (hI : ∀ s, I s < 3) (hf : ∀ v s, f v s < 3) :
    (su fun q => su fun p => bi (OL J I f q p) * (HL J I f Lb La q p - (su fun w => bi (Lb q w) * lam J I f w) - su fun t => bi (La p t) * sig J I f t)) +
      (su fun q => su fun p => bi (OR J I f q p) * (HR J I f Lb La q p - (su fun w => bi (Lb w q) * rho J I f w) - su fun t => bi (La t p) * mu J I f t)) +
      (su fun q => su fun p => bi (Iv q p) * TV Iv J I f q p) ≤
      Q4 fun v w s t => ne v w * (ne s t * PS Iv J I f Lb La v s w t) := by
  rw [q4_mid, ← su_add, ← su_add]
  refine su_le fun q => ?_
  rw [← su_add, ← su_add]
  refine su_le fun p => ?_
  refine Int.le_trans ?_ (su_le fun w => su_le fun t => terms_le Iv hb ha hJ hI hf q p w t)
  rw [← sum_psL hb ha, ← sum_psR hb ha]
  have e : ∀ w, (su fun t => bi (OL J I f q p) * psL (J q) (J w) (I t) (Lb w q) (Lb q w) (La t p) (La p t) (f w t) + bi (OR J I f q p) * psR (J q) (J w) (I t) (Lb w q) (Lb q w) (La t p) (La p t) (f w t)
      + bi (Iv q p) * (psV (J q) (J w) (I p) (I t) (f w p) (f q t) - psD (J q) (J w) (I p) (I t) (f w t) (f w p) (f q t) (Iv w t) (Iv w p) (Iv q t) - (bi (decide (q = w)) + bi (decide (p = t))))) =
      bi (OL J I f q p) * (su fun t => psL (J q) (J w) (I t) (Lb w q) (Lb q w) (La t p) (La p t) (f w t)) + bi (OR J I f q p) * (su fun t => psR (J q) (J w) (I t) (Lb w q) (Lb q w) (La t p) (La p t) (f w t))
      + bi (Iv q p) * (su fun t => psV (J q) (J w) (I p) (I t) (f w p) (f q t) - psD (J q) (J w) (I p) (I t) (f w t) (f w p) (f q t) (Iv w t) (Iv w p) (Iv q t) - (bi (decide (q = w)) + bi (decide (p = t)))) := by
    intro w
    rw [su_add, su_add, su_smul, su_smul, su_smul]
  rw [su_congr e, su_add, su_add, su_smul, su_smul, su_smul]
  unfold TV
  exact Int.le_refl _
end

section
variable {m n L a b : Nat} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat}
/-- `combine_exact` with the terms of the pairs in the wrong order -/
theorem NearAny.combine_inv (h : NearAny L a b D sb sa) :
    (su fun v => su fun w => bi (LB D sb v w) * (2 * (pos (dev (ga sa) a (pl (gb sb v) 1)) * (pos (dev (ga sa) a (pl (gb sb v) 1)) + 1)))) +
      (su fun s => su fun t => bi (LA D sa s t) * (2 * (pos (dev (gb sb) b (pl (ga sa s) 2)) * (pos (dev (gb sb) b (pl (ga sa s) 2)) + 1)))) +
      (su fun q => su fun p => bi (OL (gb sb) (ga sa) (off D sb sa) q p) * VL a b D sb sa q p) +
      (su fun q => su fun p => bi (OR (gb sb) (ga sa) (off D sb sa) q p) * VR a b D sb sa q p) +
      4 * (su fun q => su fun p => bi (IV D sb sa q p) * TV (IV D sb sa) (gb sb) (ga sa) (off D sb sa) q p) ≤
      PBx a D sb sa + PAx b D sb sa + 4 * Q4 (NQ D sb sa) := by
  have ob := ord_b (D := D) h.rb
  have oa := ord_a (D := D) h.ra
  have t1 := type_exact (OL (gb sb) (ga sa) (off D sb sa)) ob oa (fun i => pl i 2) (fun j => pl j 1) (fun q p r => ol_iff r) (fun q p r => opp_rev (gb_lt sb q) (ol_iff r)) (HL (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa))
    (fun q => pos (-dev (ga sa) a (pl (gb sb q) 1))) (fun p => pos (-dev (gb sb) b (pl (ga sa p) 2)))
  have t2 := type_exact (OR (gb sb) (ga sa) (off D sb sa)) ob.rev oa.rev (fun i => pl i 2) (fun j => pl j 1) (fun q p r => or_iff r) (fun q p r => opp_rev (gb_lt sb q) (or_iff r)) (HR (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa))
    (fun q => pos (-dev (ga sa) a (pl (gb sb q) 1))) (fun p => pos (-dev (gb sb) b (pl (ga sa p) 2)))
  have s1 := type_split (Rb := LB D sb) (Ra := LA D sa) (OL (gb sb) (ga sa) (off D sb sa)) (HL (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa)) (lam (gb sb) (ga sa) (off D sb sa)) (sig (gb sb) (ga sa) (off D sb sa))
  have s2 := type_split (Rb := fun x y => LB D sb y x) (Ra := fun x y => LA D sa y x) (OR (gb sb) (ga sa) (off D sb sa)) (HR (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa)) (rho (gb sb) (ga sa) (off D sb sa)) (mu (gb sb) (ga sa) (off D sb sa))
  have p1 := pair_sum_exact (R := LB D sb) (fun v => dev (ga sa) a (pl (gb sb v) 1)) (rho (gb sb) (ga sa) (off D sb sa)) (lam (gb sb) (ga sa) (off D sb sa)) (eb (OL (gb sb) (ga sa) (off D sb sa))) (eb (OR (gb sb) (ga sa) (off D sb sa)))
    (fun v w r => by rw [ob.grp v w r]) (fun _ => su_nonneg fun _ => bi_nonneg _) (fun _ => su_nonneg fun _ => bi_nonneg _) (eb_nonneg _) (eb_nonneg _)
  have p2 := pair_sum_exact (R := LA D sa) (fun s => dev (gb sb) b (pl (ga sa s) 2)) (mu (gb sb) (ga sa) (off D sb sa)) (sig (gb sb) (ga sa) (off D sb sa)) (ea (OL (gb sb) (ga sa) (off D sb sa))) (ea (OR (gb sb) (ga sa) (off D sb sa)))
    (fun v w r => by rw [oa.grp v w r]) (fun _ => su_nonneg fun _ => bi_nonneg _) (fun _ => su_nonneg fun _ => bi_nonneg _) (ea_nonneg _) (ea_nonneg _)
  have z := terms_sum_full (IV D sb sa) ob oa (gb_lt sb) h.ga_lt (off_lt D sb sa)
  rw [s1] at z
  have z := (congrArg (· ≤ _) (congrArg (· + _) (congrArg (_ + ·) s2))).mp z
  unfold PBx PAx VL VR
  have e : Q4 (NQ D sb sa) = Q4 fun v w s t => ne v w * (ne s t * PS (IV D sb sa) (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa) v s w t) := rfl
  rw [← e] at z
  have t2 : _ ≤ 4 * (su fun q => su fun p => bi (OR (gb sb) (ga sa) (off D sb sa) q p) * HR (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa) q p) -
      (su fun q => lf (LB D sb) q * (2 * (eb (OR (gb sb) (ga sa) (off D sb sa)) q * (eb (OR (gb sb) (ga sa) (off D sb sa)) q - 1)) + 4 * (eb (OR (gb sb) (ga sa) (off D sb sa)) q * pos (-dev (ga sa) a (pl (gb sb q) 1))))) -
      su fun p => lf (LA D sa) p * (2 * (ea (OR (gb sb) (ga sa) (off D sb sa)) p * (ea (OR (gb sb) (ga sa) (off D sb sa)) p - 1)) + 4 * (ea (OR (gb sb) (ga sa) (off D sb sa)) p * pos (-dev (gb sb) b (pl (ga sa p) 2)))) := t2
  omega
end
end BookCrossing.Stable
