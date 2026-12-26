import BookCrossing.Stable.Pair
/-!
# Sums over the wrong edges between opposite groups

`O q p` tells whether the edge `q p` is a wrong edge of one of the two types. `Rb` and `Ra` are the orders of the vertices within the groups, for the second type from right to left.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

section
variable {n m : Nat} {J : Fin n → Nat} {I : Fin m → Nat} {Rb : Fin n → Fin n → Bool} {Ra : Fin m → Fin m → Bool} (O : Fin n → Fin m → Bool)
/-- the number of wrong edges at `q` -/
def eb (q : Fin n) : Int := su fun p => bi (O q p)
/-- the number of wrong edges at `p` -/
def ea (p : Fin m) : Int := su fun q => bi (O q p)
theorem eb_nonneg (q : Fin n) : 0 ≤ eb O q := su_nonneg fun _ => bi_nonneg _
theorem ea_nonneg (p : Fin m) : 0 ≤ ea O p := su_nonneg fun _ => bi_nonneg _

theorem type_bound (hb : Ord J Rb) (ha : Ord I Ra) (cb ca : Nat → Nat) (hO : ∀ q p, O q p = true → I p = ca (J q)) (hO' : ∀ q p, O q p = true → J q = cb (I p))
    (H T : Fin n → Fin m → Int) (u : Fin n → Int) (v : Fin m → Int)
    (edge : ∀ q p, O q p = true → T q p ≤ 4 * H q p - 3 * rg Rb q * (2 * lf Ra p + 1) - 3 * rg Ra p * (2 * lf Rb q + 1) - 4 * rg Rb q * u q - 4 * rg Ra p * v p) :
    (su fun q => su fun p => bi (O q p) * T q p) ≤ 4 * (su fun q => su fun p => bi (O q p) * H q p)
      - (su fun q => rg Rb q * (3 * (eb O q * eb O q) + 4 * (eb O q * u q))) - su fun p => rg Ra p * (3 * (ea O p * ea O p) + 4 * (ea O p * v p)) := by
  have h1 : (su fun q => rg Rb q * (3 * (eb O q * eb O q) + 4 * (eb O q * u q))) ≤ su fun q => su fun p => bi (O q p) * (3 * rg Rb q * (2 * lf Ra p + 1) + 4 * rg Rb q * u q) := by
    refine su_le fun q => ?_
    have g1 := ha.rank (O q) (ca (J q)) fun p e => hO q p e
    have g2 := Int.mul_le_mul_of_nonneg_left g1 (rg_nonneg (R := Rb) q)
    have g3 : (su fun p => bi (O q p) * (3 * rg Rb q * (2 * lf Ra p + 1) + 4 * rg Rb q * u q)) = 3 * rg Rb q * (su fun p => bi (O q p) * (2 * lf Ra p + 1)) + 4 * rg Rb q * u q * eb O q := by
      unfold eb
      rw [← su_smul, ← su_smul, ← su_add]
      exact su_congr fun p => by grind
    rw [g3]
    show rg Rb q * (3 * ((su fun p => bi (O q p)) * (su fun p => bi (O q p))) + 4 * ((su fun p => bi (O q p)) * u q)) ≤ 3 * rg Rb q * (su fun p => bi (O q p) * (2 * lf Ra p + 1)) + 4 * rg Rb q * u q * su fun p => bi (O q p)
    grind
  have h2 : (su fun p => rg Ra p * (3 * (ea O p * ea O p) + 4 * (ea O p * v p))) ≤ su fun q => su fun p => bi (O q p) * (3 * rg Ra p * (2 * lf Rb q + 1) + 4 * rg Ra p * v p) := by
    rw [su_comm fun q p => bi (O q p) * (3 * rg Ra p * (2 * lf Rb q + 1) + 4 * rg Ra p * v p)]
    refine su_le fun p => ?_
    have g1 := hb.rank (fun q => O q p) (cb (I p)) fun q e => hO' q p e
    have g2 := Int.mul_le_mul_of_nonneg_left g1 (rg_nonneg (R := Ra) p)
    have g3 : (su fun q => bi (O q p) * (3 * rg Ra p * (2 * lf Rb q + 1) + 4 * rg Ra p * v p)) = 3 * rg Ra p * (su fun q => bi (O q p) * (2 * lf Rb q + 1)) + 4 * rg Ra p * v p * ea O p := by
      unfold ea
      rw [← su_smul, ← su_smul, ← su_add]
      exact su_congr fun q => by grind
    rw [g3]
    show rg Ra p * (3 * ((su fun q => bi (O q p)) * (su fun q => bi (O q p))) + 4 * ((su fun q => bi (O q p)) * v p)) ≤ 3 * rg Ra p * (su fun q => bi (O q p) * (2 * lf Rb q + 1)) + 4 * rg Ra p * v p * su fun q => bi (O q p)
    grind
  have h3 : (su fun q => su fun p => bi (O q p) * T q p) ≤ su fun q => su fun p => 4 * (bi (O q p) * H q p) - bi (O q p) * (3 * rg Rb q * (2 * lf Ra p + 1) + 4 * rg Rb q * u q) - bi (O q p) * (3 * rg Ra p * (2 * lf Rb q + 1) + 4 * rg Ra p * v p) := by
    refine su_le fun q => su_le fun p => ?_
    have g := bi_mul_le (edge q p)
    grind
  rw [su_congr fun q => (su_sub _ _).trans (congrArg (· - _) ((su_sub _ _).trans (congrArg (· - _) (su_smul _ _)))), su_sub, su_sub, su_smul] at h3
  omega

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
end BookCrossing.Stable
