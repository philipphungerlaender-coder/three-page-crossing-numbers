import BookCrossing.Quad.Close
import BookCrossing.Quad.Words
/-!
# The number of crossings, written with the words

`Close.raw`: a lower bound for the number of crossings of a drawing close to the construction, in terms of the wrong edges between opposite groups, the pairs of vertices in the wrong order and the words of the pairs of vertices of each group.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

/-- What a word costs, compared with the word in which every letter occurs `a` times. -/
def W3 {k : Nat} (a : Int) (N : Fin k → Nat) : Int :=
  2 * ((gs N 0 - a) * (gs N 0 - a + 1)) + 2 * ((gs N 1 - a) * (gs N 1 - a + 1)) + 2 * ((gs N 2 - a) * (gs N 2 - a + 1))
theorem W3_nonneg {k : Nat} (a : Int) (N : Fin k → Nat) : 0 ≤ W3 a N := by
  have h0 := mul_succ_nonneg (gs N 0 - a)
  have h1 := mul_succ_nonneg (gs N 1 - a)
  have h2 := mul_succ_nonneg (gs N 2 - a)
  unfold W3; omega

section
variable {m n : Nat} (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat)
/-- the terms of a wrong edge between opposite groups with `f = 2` -/
def EL (q : Fin n) (p : Fin m) : Int :=
  HL (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa) q p - (su fun w => bi (LB D sb q w) * lam (gb sb) (ga sa) (off D sb sa) w) - su fun t => bi (LA D sa p t) * sig (gb sb) (ga sa) (off D sb sa) t
/-- the terms of a wrong edge between opposite groups with `f = 1` -/
def ER (q : Fin n) (p : Fin m) : Int :=
  HR (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa) q p - (su fun w => bi (LB D sb w q) * rho (gb sb) (ga sa) (off D sb sa) w) - su fun t => bi (LA D sa t p) * mu (gb sb) (ga sa) (off D sb sa) t
/-- the cost of the word of a pair of vertices of the second part, and of the first part -/
def XB (a : Nat) (v w : Fin n) : Int := W3 a (WB D sb sa v w)
def XA (b : Nat) (s t : Fin m) : Int := W3 b (WA D sb sa s t)

variable {D sb sa} {L a b : Nat}
theorem raw_b (a : Nat) : 2 * (su fun v => su fun w => bi (LB D sb v w) * su fun s => su fun t => CB D sb sa v w s t) = NB D sb * (2 * tri a (3 * a - m)) + su fun v => su fun w => bi (LB D sb v w) * XB D sb sa a v w := by
  unfold NB
  rw [← su_smul', ← su_add, ← su_smul]
  refine su_congr fun v => ?_
  rw [← su_smul', ← su_add, ← su_smul]
  refine su_congr fun w => ?_
  rw [← Int.mul_add, Int.mul_left_comm]
  refine congrArg (bi (LB D sb v w) * ·) ?_
  have k := word_all a (WB D sb sa v w) (fun s => pl_lt _ _)
  have k' : (su fun s => su fun t => CB D sb sa v w s t) = su fun s => su fun t => ne s t * bi (Nat.beq (WB D sb sa v w s) (WB D sb sa v w t)) := rfl
  rw [k', ← k]; unfold XB W3; omega
theorem raw_a (b : Nat) : 2 * (su fun s => su fun t => bi (LA D sa s t) * su fun v => su fun w => CA D sb sa v w s t) = NA D sa * (2 * tri b (3 * b - n)) + su fun s => su fun t => bi (LA D sa s t) * XA D sb sa b s t := by
  unfold NA
  rw [← su_smul', ← su_add, ← su_smul]
  refine su_congr fun s => ?_
  rw [← su_smul', ← su_add, ← su_smul]
  refine su_congr fun t => ?_
  rw [← Int.mul_add, Int.mul_left_comm]
  refine congrArg (bi (LA D sa s t) * ·) ?_
  have k := word_all b (WA D sb sa s t) (fun s => pl_lt _ _)
  have k' : (su fun v => su fun w => CA D sb sa v w s t) = su fun v => su fun w => ne v w * bi (Nat.beq (WA D sb sa s t v) (WA D sb sa s t w)) := rfl
  rw [k', ← k]; unfold XA W3; omega

/-- **The number of crossings of a drawing close to the construction.** The last term on the left side belongs to the pairs of vertices in the wrong order. -/
theorem Close.raw (h : Close L a b D sb sa) :
    tri a (3 * a - m) * tri b (3 * b - n) + (4 * (su fun q => su fun p => bi (OL (gb sb) (ga sa) (off D sb sa) q p) * EL D sb sa q p) + 4 * (su fun q => su fun p => bi (OR (gb sb) (ga sa) (off D sb sa) q p) * ER D sb sa q p))
      + ((su fun v => su fun w => bi (LB D sb v w) * XB D sb sa a v w) + su fun s => su fun t => bi (LA D sa s t) * XA D sb sa b s t)
      + (4 * Q4 (fun v w s t => bi (SR D sb sa v w s t)) + 4 * Q4 (fun v w s t => bi (SL D sb sa v w s t)) + 4 * Q4 (EX D sb sa)) + 2 * Q4 (fun v w s t => bi (DP D sb sa v s w t)) + 4 * (su fun q => su fun p => bi (IV D sb sa q p) * TV (IV D sb sa) (gb sb) (ga sa) (off D sb sa) q p) ≤
      4 * crossings D + 4 * Q4 (fun v w s t => bi (DX D sb sa v s w t)) + (sqd (ga sa) a - (3 * a - m)) * (sqd (gb sb) b - (3 * b - n)) := by
  have ob := ord_b (D := D) h.rb
  have oa := ord_a (D := D) h.ra
  have c1 := collectQ h.rb h.ra h.obb h.oaa h.oba h.oab
  have z := terms_sum (IV D sb sa) ob oa (gb_lt sb) h.ga_lt (off_lt D sb sa)
  have e : Q4 (NQ D sb sa) = Q4 fun v w s t => ne v w * (ne s t * PS (IV D sb sa) (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa) v s w t) := rfl
  rw [← e] at z
  have z : (su fun q => su fun p => bi (OL (gb sb) (ga sa) (off D sb sa) q p) * EL D sb sa q p) + (su fun q => su fun p => bi (OR (gb sb) (ga sa) (off D sb sa) q p) * ER D sb sa q p) + (su fun q => su fun p => bi (IV D sb sa q p) * TV (IV D sb sa) (gb sb) (ga sa) (off D sb sa) q p) ≤ Q4 (NQ D sb sa) := z
  rw [raw_b a, raw_a b] at c1
  have h8 : 2 * NB D sb = tri b (3 * b - n) + (sqd (gb sb) b - (3 * b - n)) := pairs_eq ob (gb_lt sb)
  have h9 : 2 * NA D sa = tri a (3 * a - m) + (sqd (ga sa) a - (3 * a - m)) := pairs_eq oa h.ga_lt
  have r1 : ∀ Ta Tb nb na h2 g2 : Int, 2 * nb = Tb + h2 → 2 * na = Ta + g2 → nb * (2 * Ta) + na * (2 * Tb) - 4 * (nb * na) = Ta * Tb - g2 * h2 := by
    intro Ta Tb nb na h2 g2 e1 e2
    have e3 : nb * (2 * Ta) = 2 * nb * Ta := by grind
    have e4 : na * (2 * Tb) = 2 * na * Tb := by grind
    have e5 : 4 * (nb * na) = 2 * nb * (2 * na) := by grind
    rw [e3, e4, e5, e1, e2]; grind
  have r2 := r1 _ _ _ _ _ _ h8 h9
  omega
end

section
variable {m n : Nat} (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat)
/-- the outer edge between two neighbouring groups has another page than the two edges at its ends, and these have the same page -/
def SR2 (v w : Fin n) (s t : Fin m) : Bool := SR D sb sa v w s t && Nat.beq (off D sb sa v s) (off D sb sa w t)
def SL2 (v w : Fin n) (s t : Fin m) : Bool := SL D sb sa v w s t && Nat.beq (off D sb sa v s) (off D sb sa w t)
/-- `v` is left of `w`, there is a wrong edge between opposite groups at one of them, and a wrong edge to a neighbouring group at the other one -/
def XR (v w : Fin n) (s t : Fin m) : Bool := LB D sb v w && ((Nat.beq (ga sa t) (gb sb v) && Nat.beq (off D sb sa v t) 2) && OP D sb sa w s)
def XL (v w : Fin n) (s t : Fin m) : Bool := LB D sb v w && (OP D sb sa v s && (Nat.beq (ga sa t) (pl (gb sb w) 2) && Nat.beq (off D sb sa w t) 1))
/-- everything that is left over and does not belong to the wrong edges between opposite groups -/
def surplus (a b : Nat) : Int :=
  ((su fun v => su fun w => bi (LB D sb v w) * XB D sb sa a v w) + su fun s => su fun t => bi (LA D sa s t) * XA D sb sa b s t) +
    4 * ((Q4 (fun v w s t => bi (SR D sb sa v w s t)) + Q4 fun v w s t => bi (SR2 D sb sa v w s t)) + (Q4 (fun v w s t => bi (SL D sb sa v w s t)) + Q4 fun v w s t => bi (SL2 D sb sa v w s t)))
variable {D sb sa} {L a b : Nat}
theorem EX_eq (h : Close L a b D sb sa) (v w : Fin n) (s t : Fin m) : EX D sb sa v w s t = bi (SR2 D sb sa v w s t) + bi (SL2 D sb sa v w s t) + bi (XR D sb sa v w s t) + bi (XL D sb sa v w s t) := by
  unfold EX exS
  cases r : LB D sb v w
  · have h1 : SR D sb sa v w s t = false := by unfold SR; exact nR_b r
    have h2 : SL D sb sa v w s t = false := by unfold SL; exact nL_b r
    unfold SR2 SL2 XR XL
    rw [h1, h2, r]; rfl
  · have g := (ord_b (D := D) h.rb).grp v w r
    unfold SR2 SL2 XR XL SR SL OP
    rw [r, ← g]; rfl
/-- **The number of crossings of a drawing close to the construction**, with everything that is left over. -/
theorem Close.raw' (h : Close L a b D sb sa) :
    tri a (3 * a - m) * tri b (3 * b - n) + (4 * (su fun q => su fun p => bi (OL (gb sb) (ga sa) (off D sb sa) q p) * EL D sb sa q p) + 4 * (su fun q => su fun p => bi (OR (gb sb) (ga sa) (off D sb sa) q p) * ER D sb sa q p))
      + surplus D sb sa a b + (4 * Q4 (fun v w s t => bi (XR D sb sa v w s t)) + 4 * Q4 (fun v w s t => bi (XL D sb sa v w s t))) + 2 * Q4 (fun v w s t => bi (DP D sb sa v s w t)) + 4 * (su fun q => su fun p => bi (IV D sb sa q p) * TV (IV D sb sa) (gb sb) (ga sa) (off D sb sa) q p) ≤
      4 * crossings D + 4 * Q4 (fun v w s t => bi (DX D sb sa v s w t)) + (sqd (ga sa) a - (3 * a - m)) * (sqd (gb sb) b - (3 * b - n)) := by
  have k := h.raw
  have e : Q4 (EX D sb sa) = Q4 (fun v w s t => bi (SR2 D sb sa v w s t)) + Q4 (fun v w s t => bi (SL2 D sb sa v w s t)) + Q4 (fun v w s t => bi (XR D sb sa v w s t)) + Q4 fun v w s t => bi (XL D sb sa v w s t) := by
    rw [← q4_add, ← q4_add, ← q4_add]
    exact su_congr fun v => su_congr fun w => su_congr fun s => su_congr fun t => EX_eq h v w s t
  unfold surplus
  omega
/-- the parts of `surplus` -/
theorem surplus_parts : 0 ≤ (su fun v => su fun w => bi (LB D sb v w) * XB D sb sa a v w) ∧ 0 ≤ (su fun s => su fun t => bi (LA D sa s t) * XA D sb sa b s t) ∧
    0 ≤ (Q4 fun v w s t => bi (SR D sb sa v w s t)) ∧ 0 ≤ (Q4 fun v w s t => bi (SR2 D sb sa v w s t)) ∧ 0 ≤ (Q4 fun v w s t => bi (SL D sb sa v w s t)) ∧ 0 ≤ Q4 fun v w s t => bi (SL2 D sb sa v w s t) :=
  ⟨su_nonneg fun _ => su_nonneg fun _ => Int.mul_nonneg (bi_nonneg _) (W3_nonneg _ _), su_nonneg fun _ => su_nonneg fun _ => Int.mul_nonneg (bi_nonneg _) (W3_nonneg _ _), q4_nonneg, q4_nonneg, q4_nonneg, q4_nonneg⟩
end
end BookCrossing.Stable
