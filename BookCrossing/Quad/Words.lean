import BookCrossing.Quad.Collect
/-!
# The words of the pairs of vertices of a group

If all three letters of a word occurred equally often, a pair of vertices would cost `tri`. The number of pairs of equal letters is computed exactly: `PB` and `PA` belong to the letter of the opposite group, `others` to the two other letters.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

/-- the number of pairs of indices with the same value -/
theorem word_sq {m : Nat} (N : Fin m → Nat) (hN : ∀ s, N s < 3) : (su fun s => su fun t => ne s t * bi (Nat.beq (N s) (N t))) = gs N 0 * gs N 0 + gs N 1 * gs N 1 + gs N 2 * gs N 2 - m := by
  unfold gs
  rw [← su_mul, ← su_mul, ← su_mul, ← su_add, ← su_add]
  have h2 : ∀ s, (su fun t => ne s t * bi (Nat.beq (N s) (N t))) = (su fun t => bi (Nat.beq (N s) 0) * bi (Nat.beq (N t) 0)) + (su fun t => bi (Nat.beq (N s) 1) * bi (Nat.beq (N t) 1)) +
      (su fun t => bi (Nat.beq (N s) 2) * bi (Nat.beq (N t) 2)) - 1 := by
    intro s
    have h3 := su_eq s fun t => bi (Nat.beq (N s) (N t))
    rw [bi_true (Nat.beq_refl _)] at h3
    rw [← su_add, ← su_add]
    rw [show (su fun t => ne s t * bi (Nat.beq (N s) (N t))) = (su fun t => bi (Nat.beq (N s) (N t))) - su fun t => bi (decide (s = t)) * bi (Nat.beq (N s) (N t)) by
      rw [← su_sub]; exact su_congr fun t => by unfold ne; rw [Int.sub_mul, Int.one_mul], h3]
    refine congrArg (· - 1) (su_congr fun t => ?_)
    have g1 := hN s
    have g2 := hN t
    rcases (by omega : N s = 0 ∨ N s = 1 ∨ N s = 2) with e | e | e <;> rcases (by omega : N t = 0 ∨ N t = 1 ∨ N t = 2) with e' | e' | e' <;> rw [e, e'] <;> rfl
  rw [su_congr h2, su_sub, su_const, Int.one_mul]
/-- the number of pairs with the same letter in a word -/
theorem word_all {m : Nat} (a : Nat) (N : Fin m → Nat) (hN : ∀ s, N s < 3) :
    2 * tri a (3 * a - m) + 2 * ((gs N 0 - a) * (gs N 0 - a + 1)) + 2 * ((gs N 1 - a) * (gs N 1 - a + 1)) + 2 * ((gs N 2 - a) * (gs N 2 - a + 1)) =
      2 * su fun s => su fun t => ne s t * bi (Nat.beq (N s) (N t)) := by
  rw [word_sq N hN]
  have h4 := size_sum hN
  have g : gs N 0 = m - gs N 1 - gs N 2 := by omega
  unfold tri; rw [g]; grind
/-- What the two other letters of a word cost, if they occur `g` and `g'` times. -/
def others (a g g' : Int) : Int := 2 * ((g - a) * (g - a + 1)) + 2 * ((g' - a) * (g' - a + 1))
theorem others_nonneg (a g g' : Int) : 0 ≤ others a g g' := by
  have := mul_succ_nonneg (g - a)
  have := mul_succ_nonneg (g' - a)
  unfold others; omega
theorem others_four {a g g' : Int} (h : g ≤ a - 2 ∨ g' ≤ a - 2) : 4 ≤ others a g g' := by
  have h1 := mul_succ_nonneg (g - a)
  have h2 := mul_succ_nonneg (g' - a)
  have two : ∀ z : Int, z ≤ -2 → 2 ≤ z * (z + 1) := fun z h => by
    have := Int.mul_nonneg (by omega : 0 ≤ -2 - z) (by omega : 0 ≤ 1 - z); grind
  unfold others
  rcases h with h | h
  · have := two (g - a) (by omega); omega
  · have := two (g' - a) (by omega); omega
theorem wB_one : ∀ (j i g g' : Fin 3), bi (Nat.beq (wB j.val i.val g.val g'.val) 1) = bi (Nat.beq i.val j.val && Nat.beq g.val 1) + bi (Nat.beq i.val (pl j.val 1)) + bi (Nat.beq i.val (pl j.val 2) && Nat.beq g'.val 2) := by decide +kernel
theorem wA_two : ∀ (i j g g' : Fin 3), bi (Nat.beq (wA i.val j.val g.val g'.val) 2) = bi (Nat.beq j.val i.val && Nat.beq g'.val 2) + bi (Nat.beq j.val (pl i.val 2)) + bi (Nat.beq j.val (pl i.val 1) && Nat.beq g.val 1) := by decide +kernel

section
variable {m n : Nat} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat}
/-- the number of additional pairs with the same letter in the words of the pairs of one group -/
def PB (a : Nat) (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) : Int :=
  su fun v => su fun w => bi (LB D sb v w) * (2 * ((dev (ga sa) a (pl (gb sb v) 1) + rho (gb sb) (ga sa) (off D sb sa) v + lam (gb sb) (ga sa) (off D sb sa) w) *
    (dev (ga sa) a (pl (gb sb v) 1) + rho (gb sb) (ga sa) (off D sb sa) v + lam (gb sb) (ga sa) (off D sb sa) w + 1)))
def PA (b : Nat) (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) : Int :=
  su fun s => su fun t => bi (LA D sa s t) * (2 * ((dev (gb sb) b (pl (ga sa s) 2) + mu (gb sb) (ga sa) (off D sb sa) s + sig (gb sb) (ga sa) (off D sb sa) t) *
    (dev (gb sb) b (pl (ga sa s) 2) + mu (gb sb) (ga sa) (off D sb sa) s + sig (gb sb) (ga sa) (off D sb sa) t + 1)))
/-- the words of the pairs of the second part -/
theorem words_b_eq (ga_lt : ∀ s, ga sa s < 3) (ob : Ord (gb sb) (LB D sb)) (a : Nat) :
    2 * (su fun v => su fun w => bi (LB D sb v w) * su fun s => su fun t => CB D sb sa v w s t) = NB D sb * (2 * tri a (3 * a - m)) + PB a D sb sa +
      su fun v => su fun w => bi (LB D sb v w) * others a (gs (WB D sb sa v w) 0) (gs (WB D sb sa v w) 2) := by
  unfold NB PB
  rw [← su_smul', ← su_add, ← su_add, ← su_smul]
  refine su_congr fun v => ?_
  rw [← su_smul', ← su_add, ← su_add, ← su_smul]
  refine su_congr fun w => ?_
  rw [← Int.mul_add, ← Int.mul_add, Int.mul_left_comm]
  refine bi_mul_congr fun r => ?_
  have g := ob.grp v w r
  have e : gs (WB D sb sa v w) 1 = rho (gb sb) (ga sa) (off D sb sa) v + gs (ga sa) (pl (gb sb v) 1) + lam (gb sb) (ga sa) (off D sb sa) w := by
    unfold gs rho lam
    rw [← su_add, ← su_add, ← g]
    exact su_congr fun s => wB_one ⟨gb sb v, gb_lt sb v⟩ ⟨ga sa s, ga_lt s⟩ ⟨off D sb sa v s, off_lt D sb sa v s⟩ ⟨off D sb sa w s, off_lt D sb sa w s⟩
  have k := word_all a (WB D sb sa v w) (fun s => pl_lt _ _)
  rw [show dev (ga sa) a (pl (gb sb v) 1) + rho (gb sb) (ga sa) (off D sb sa) v + lam (gb sb) (ga sa) (off D sb sa) w = gs (WB D sb sa v w) 1 - (a : Int) by rw [e]; unfold dev; omega]
  have k' : (su fun s => su fun t => CB D sb sa v w s t) = su fun s => su fun t => ne s t * bi (Nat.beq (WB D sb sa v w s) (WB D sb sa v w t)) := rfl
  rw [k', ← k]; unfold others; omega
/-- the words of the pairs of the first part -/
theorem words_a_eq (ga_lt : ∀ s, ga sa s < 3) (oa : Ord (ga sa) (LA D sa)) (b : Nat) :
    2 * (su fun s => su fun t => bi (LA D sa s t) * su fun v => su fun w => CA D sb sa v w s t) = NA D sa * (2 * tri b (3 * b - n)) + PA b D sb sa +
      su fun s => su fun t => bi (LA D sa s t) * others b (gs (WA D sb sa s t) 0) (gs (WA D sb sa s t) 1) := by
  unfold NA PA
  rw [← su_smul', ← su_add, ← su_add, ← su_smul]
  refine su_congr fun s => ?_
  rw [← su_smul', ← su_add, ← su_add, ← su_smul]
  refine su_congr fun t => ?_
  rw [← Int.mul_add, ← Int.mul_add, Int.mul_left_comm]
  refine bi_mul_congr fun r => ?_
  have g := oa.grp s t r
  have e : gs (WA D sb sa s t) 2 = sig (gb sb) (ga sa) (off D sb sa) t + gs (gb sb) (pl (ga sa s) 2) + mu (gb sb) (ga sa) (off D sb sa) s := by
    unfold gs sig mu
    rw [← su_add, ← su_add, ← g]
    exact su_congr fun v => wA_two ⟨ga sa s, ga_lt s⟩ ⟨gb sb v, gb_lt sb v⟩ ⟨off D sb sa v s, off_lt D sb sa v s⟩ ⟨off D sb sa v t, off_lt D sb sa v t⟩
  have k := word_all b (WA D sb sa s t) (fun s => pl_lt _ _)
  rw [show dev (gb sb) b (pl (ga sa s) 2) + mu (gb sb) (ga sa) (off D sb sa) s + sig (gb sb) (ga sa) (off D sb sa) t = gs (WA D sb sa s t) 2 - (b : Int) by rw [e]; unfold dev; omega]
  have k' : (su fun v => su fun w => CA D sb sa v w s t) = su fun v => su fun w => ne v w * bi (Nat.beq (WA D sb sa s t v) (WA D sb sa s t w)) := rfl
  rw [k', ← k]; unfold others; omega
/-- only the letter of the opposite group -/
theorem words_b_le (ga_lt : ∀ s, ga sa s < 3) (ob : Ord (gb sb) (LB D sb)) (a : Nat) :
    NB D sb * (2 * tri a (3 * a - m)) + PB a D sb sa ≤ 2 * su fun v => su fun w => bi (LB D sb v w) * su fun s => su fun t => CB D sb sa v w s t := by
  have h : 0 ≤ su fun v => su fun w => bi (LB D sb v w) * others a (gs (WB D sb sa v w) 0) (gs (WB D sb sa v w) 2) := su_nonneg fun _ => su_nonneg fun _ => Int.mul_nonneg (bi_nonneg _) (others_nonneg _ _ _)
  rw [words_b_eq ga_lt ob a]; omega
theorem words_a_le (ga_lt : ∀ s, ga sa s < 3) (oa : Ord (ga sa) (LA D sa)) (b : Nat) :
    NA D sa * (2 * tri b (3 * b - n)) + PA b D sb sa ≤ 2 * su fun s => su fun t => bi (LA D sa s t) * su fun v => su fun w => CA D sb sa v w s t := by
  have h : 0 ≤ su fun s => su fun t => bi (LA D sa s t) * others b (gs (WA D sb sa s t) 0) (gs (WA D sb sa s t) 1) := su_nonneg fun _ => su_nonneg fun _ => Int.mul_nonneg (bi_nonneg _) (others_nonneg _ _ _)
  rw [words_a_eq ga_lt oa b]; omega
end
end BookCrossing.Stable
