import BookCrossing.Stable.Edge
/-!
# The two types of wrong edges between opposite groups
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

section
variable {n m : Nat} (J : Fin n → Nat) (I : Fin m → Nat) (f : Fin n → Fin m → Nat) (Lb : Fin n → Fin n → Bool) (La : Fin m → Fin m → Bool)
/-- wrong edges between opposite groups with `f = 2` -/
def OL (q : Fin n) (p : Fin m) : Bool := Nat.beq (I p) (pl (J q) 1) && Nat.beq (f q p) 2
/-- wrong edges between opposite groups with `f = 1` -/
def OR (q : Fin n) (p : Fin m) : Bool := Nat.beq (I p) (pl (J q) 1) && Nat.beq (f q p) 1
/-! numbers of wrong edges to the neighbouring groups -/
def rho (v : Fin n) : Int := su fun t => bi (Nat.beq (I t) (J v) && Nat.beq (f v t) 1)
def lam (v : Fin n) : Int := su fun t => bi (Nat.beq (I t) (pl (J v) 2) && Nat.beq (f v t) 2)
def sig (t : Fin m) : Int := su fun w => bi (Nat.beq (J w) (I t) && Nat.beq (f w t) 2)
def mu (t : Fin m) : Int := su fun w => bi (Nat.beq (J w) (pl (I t) 1) && Nat.beq (f w t) 1)
def xr (w : Fin n) : Int := su fun t => bi (Nat.beq (I t) (J w) && !Nat.beq (f w t) 0)
def xl (w : Fin n) : Int := su fun t => bi (Nat.beq (I t) (pl (J w) 2) && !Nat.beq (f w t) 0)
def yl (t : Fin m) : Int := su fun w => bi (Nat.beq (J w) (I t) && !Nat.beq (f w t) 0)
def yr (t : Fin m) : Int := su fun w => bi (Nat.beq (J w) (pl (I t) 1) && !Nat.beq (f w t) 0)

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
end BookCrossing.Stable
