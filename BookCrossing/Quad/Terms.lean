import BookCrossing.Quad.Edges
/-!
# The terms of the wrong edges and of the pairs in the wrong order, summed over all other vertices
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

/-! ## Wrong edges between opposite groups -/
section
variable {n m : Nat} {Rb : Fin n → Fin n → Bool} {Ra : Fin m → Fin m → Bool} (O : Fin n → Fin m → Bool)
/-- the sum of all terms that belong to one edge -/
theorem type_terms (P1 : Fin n → Bool) (P2 : Fin m → Bool) (k k' z z' : Fin n → Fin m → Int) (q : Fin n) (p : Fin m) :
    (su fun w => su fun t => bi (P1 w) * bi (P2 t) - bi (Rb w q) * bi (Ra t p) - bi (Rb q w) * bi (Ra p t) + bi (Rb w q) * k w t + bi (Ra t p) * k' w t - bi (Rb q w) * z w t - bi (Ra p t) * z' w t) =
      (su fun w => bi (P1 w)) * (su fun t => bi (P2 t)) - lf Rb q * lf Ra p - rg Rb q * rg Ra p + (su fun w => bi (Rb w q) * su fun t => k w t) + (su fun t => bi (Ra t p) * su fun w => k' w t)
        - (su fun w => bi (Rb q w) * su fun t => z w t) - su fun t => bi (Ra p t) * su fun w => z' w t := by
  have e1 : (su fun t => bi (Ra t p) * su fun w => k' w t) = su fun w => su fun t => bi (Ra t p) * k' w t := by
    rw [su_comm fun w t => bi (Ra t p) * k' w t]; exact su_congr fun t => (su_smul _ _).symm
  have e2 : (su fun t => bi (Ra p t) * su fun w => z' w t) = su fun w => su fun t => bi (Ra p t) * z' w t := by
    rw [su_comm fun w t => bi (Ra p t) * z' w t]; exact su_congr fun t => (su_smul _ _).symm
  unfold lf rg
  rw [e1, e2, ← su_mul, ← su_mul, ← su_mul, ← su_sub, ← su_sub, ← su_add, ← su_add, ← su_sub, ← su_sub]
  refine su_congr fun w => ?_
  rw [← su_smul, ← su_smul, ← su_sub, ← su_sub, ← su_add, ← su_add, ← su_sub, ← su_sub]
/-- the wrong edges to the neighbouring groups are counted at the end vertices -/
theorem type_split (H : Fin n → Fin m → Int) (Z : Fin n → Int) (Z' : Fin m → Int) :
    (su fun q => su fun p => bi (O q p) * (H q p - (su fun w => bi (Rb q w) * Z w) - su fun t => bi (Ra p t) * Z' t)) =
      (su fun q => su fun p => bi (O q p) * H q p) - (su fun q => eb O q * su fun w => bi (Rb q w) * Z w) - su fun p => ea O p * su fun t => bi (Ra p t) * Z' t := by
  have e1 : (su fun q => eb O q * su fun w => bi (Rb q w) * Z w) = su fun q => su fun p => bi (O q p) * su fun w => bi (Rb q w) * Z w := su_congr fun q => (su_smul' _ _).symm
  have e2 : (su fun p => ea O p * su fun t => bi (Ra p t) * Z' t) = su fun q => su fun p => bi (O q p) * su fun t => bi (Ra p t) * Z' t := by
    rw [su_comm fun q p => bi (O q p) * su fun t => bi (Ra p t) * Z' t]; exact su_congr fun p => (su_smul' _ _).symm
  rw [e1, e2, ← su_sub, ← su_sub]
  refine su_congr fun q => ?_
  rw [← su_sub, ← su_sub]
  exact su_congr fun p => by rw [Int.mul_sub, Int.mul_sub]
end
section
variable {n m : Nat} (J : Fin n → Nat) (I : Fin m → Nat) (f : Fin n → Fin m → Nat) (Lb : Fin n → Fin n → Bool) (La : Fin m → Fin m → Bool)
/-- main part of the terms of an edge with `f = 2` -/
def HL (q : Fin n) (p : Fin m) : Int :=
  gs J (pl (J q) 1) * gs I (pl (J q) 2) - lf Lb q * lf La p - rg Lb q * rg La p + (gs I (J q) * lf Lb q - 2 * su fun w => bi (Lb w q) * xr J I f w) + (gs J (pl (I p) 1) * lf La p - 2 * su fun t => bi (La t p) * yr J I f t)
/-- main part of the terms of an edge with `f = 1` -/
def HR (q : Fin n) (p : Fin m) : Int :=
  gs J (pl (J q) 2) * gs I (J q) - rg Lb q * rg La p - lf Lb q * lf La p + (gs I (pl (J q) 2) * rg Lb q - 2 * su fun w => bi (Lb q w) * xl J I f w) + (gs J (I p) * rg La p - 2 * su fun t => bi (La p t) * yl J I f t)

variable {J I f Lb La}
theorem sum_psL (hb : Ord J Lb) (ha : Ord I La) (q : Fin n) (p : Fin m) :
    (su fun w => su fun t => psL (J q) (J w) (I t) (Lb w q) (Lb q w) (La t p) (La p t) (f w t)) =
      HL J I f Lb La q p - (su fun w => bi (Lb q w) * lam J I f w) - su fun t => bi (La p t) * sig J I f t := by
  have h := type_terms (Rb := Lb) (Ra := La) (fun w => Nat.beq (J w) (pl (J q) 1)) (fun t => Nat.beq (I t) (pl (J q) 2))
    (fun w t => bi (Nat.beq (I t) (J w)) - 2 * bi (Nat.beq (I t) (J w) && !Nat.beq (f w t) 0))
    (fun w t => bi (Nat.beq (J w) (pl (I t) 1)) - 2 * bi (Nat.beq (J w) (pl (I t) 1) && !Nat.beq (f w t) 0))
    (fun w t => bi (Nat.beq (I t) (pl (J w) 2) && Nat.beq (f w t) 2)) (fun w t => bi (Nat.beq (J w) (I t) && Nat.beq (f w t) 2)) q p
  have e1 : ∀ w, bi (Lb w q) * (su fun t => bi (Nat.beq (I t) (J w)) - 2 * bi (Nat.beq (I t) (J w) && !Nat.beq (f w t) 0)) = gs I (J q) * bi (Lb w q) - 2 * (bi (Lb w q) * xr J I f w) := by
    intro w
    rw [su_sub, su_smul]
    show bi (Lb w q) * (gs I (J w) - 2 * xr J I f w) = _
    rw [bi_mul_congr fun r => by rw [hb.grp w q r]]
    grind
  have e2 : ∀ t, bi (La t p) * (su fun w => bi (Nat.beq (J w) (pl (I t) 1)) - 2 * bi (Nat.beq (J w) (pl (I t) 1) && !Nat.beq (f w t) 0)) = gs J (pl (I p) 1) * bi (La t p) - 2 * (bi (La t p) * yr J I f t) := by
    intro t
    rw [su_sub, su_smul]
    show bi (La t p) * (gs J (pl (I t) 1) - 2 * yr J I f t) = _
    rw [bi_mul_congr fun r => by rw [ha.grp t p r]]
    grind
  rw [su_congr e1, su_congr e2, su_sub, su_smul, su_smul, su_sub, su_smul, su_smul] at h
  refine Eq.trans ?_ h
  refine su_congr fun w => su_congr fun t => ?_
  unfold psL
  rw [wh_bi _ 2, wh_bi _ 2]
  show bi _ - bi _ - bi _ + bi _ - 2 * bi _ + bi _ - 2 * bi _ - bi _ - bi _ = _
  simp only [bi_and]
  grind
theorem sum_psR (hb : Ord J Lb) (ha : Ord I La) (q : Fin n) (p : Fin m) :
    (su fun w => su fun t => psR (J q) (J w) (I t) (Lb w q) (Lb q w) (La t p) (La p t) (f w t)) =
      HR J I f Lb La q p - (su fun w => bi (Lb w q) * rho J I f w) - su fun t => bi (La t p) * mu J I f t := by
  have h := type_terms (Rb := fun x y => Lb y x) (Ra := fun x y => La y x) (fun w => Nat.beq (J w) (pl (J q) 2)) (fun t => Nat.beq (I t) (J q))
    (fun w t => bi (Nat.beq (I t) (pl (J w) 2)) - 2 * bi (Nat.beq (I t) (pl (J w) 2) && !Nat.beq (f w t) 0))
    (fun w t => bi (Nat.beq (J w) (I t)) - 2 * bi (Nat.beq (J w) (I t) && !Nat.beq (f w t) 0))
    (fun w t => bi (Nat.beq (I t) (J w) && Nat.beq (f w t) 1)) (fun w t => bi (Nat.beq (J w) (pl (I t) 1) && Nat.beq (f w t) 1)) q p
  have e1 : ∀ w, bi (Lb q w) * (su fun t => bi (Nat.beq (I t) (pl (J w) 2)) - 2 * bi (Nat.beq (I t) (pl (J w) 2) && !Nat.beq (f w t) 0)) = gs I (pl (J q) 2) * bi (Lb q w) - 2 * (bi (Lb q w) * xl J I f w) := by
    intro w
    rw [su_sub, su_smul]
    show bi (Lb q w) * (gs I (pl (J w) 2) - 2 * xl J I f w) = _
    rw [bi_mul_congr fun r => by rw [← hb.grp q w r]]
    grind
  have e2 : ∀ t, bi (La p t) * (su fun w => bi (Nat.beq (J w) (I t)) - 2 * bi (Nat.beq (J w) (I t) && !Nat.beq (f w t) 0)) = gs J (I p) * bi (La p t) - 2 * (bi (La p t) * yl J I f t) := by
    intro t
    rw [su_sub, su_smul]
    show bi (La p t) * (gs J (I t) - 2 * yl J I f t) = _
    rw [bi_mul_congr fun r => by rw [← ha.grp p t r]]
    grind
  rw [su_congr e1, su_congr e2, su_sub, su_smul, su_smul, su_sub, su_smul, su_smul] at h
  refine Eq.trans ?_ h
  refine su_congr fun w => su_congr fun t => ?_
  unfold psR
  rw [wh_bi _ 2, wh_bi _ 2]
  show bi _ - bi _ - bi _ + bi _ - 2 * bi _ + bi _ - 2 * bi _ - bi _ - bi _ = _
  simp only [bi_and]
  grind
end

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

/-! ## All terms -/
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
/-- lower bound for the sum of all terms -/
theorem terms_sum (hb : Ord J Lb) (ha : Ord I La) (hJ : ∀ v, J v < 3) (hI : ∀ s, I s < 3) (hf : ∀ v s, f v s < 3) :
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

/-- the terms of the pairs in the wrong order have the sum 0 if there are no such pairs -/
theorem swaps_none {m n : Nat} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat} (hI : ∀ q p, IV D sb sa q p = false) :
    (su fun q => su fun p => bi (IV D sb sa q p) * TV (IV D sb sa) (gb sb) (ga sa) (off D sb sa) q p) = 0 :=
  su_zero fun q => su_zero fun p => by rw [hI, bi_false rfl, Int.zero_mul]
end BookCrossing.Stable
