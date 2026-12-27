import BookCrossing.Quad.Groups
import BookCrossing.Quad.LocalCheck0
import BookCrossing.Quad.LocalCheck1
/-!
# The inequality for two vertices of each part of a drawing
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

theorem nonneg_iff {x : Int} (h : nonneg x = true) : 0 ≤ x := by
  cases x with
  | ofNat n => exact Int.natCast_nonneg n
  | negSucc n => exact Bool.noConfusion h
theorem mem_tf (b : Bool) : b ∈ tf := by cases b <;> decide
theorem okQ_all {sv sw : Nat} (hv : sv = 0 ∨ sv = 2 ∨ sv = 4 ∨ sv = 6) (hw : sw = 0 ∨ sw = 2 ∨ sw = 4 ∨ sw = 6) : okQ sv sw = true := by
  rcases hv with rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl
  · exact locQ_00
  · exact locQ_02
  · exact locQ_04
  · exact locQ_06
  · exact locQ_20
  · exact locQ_22
  · exact locQ_24
  · exact locQ_26
  · exact locQ_40
  · exact locQ_42
  · exact locQ_44
  · exact locQ_46
  · exact locQ_60
  · exact locQ_62
  · exact locQ_64
  · exact locQ_66
theorem ineqQ_nonneg {sv sw ss st : Nat} (hv : sv = 0 ∨ sv = 2 ∨ sv = 4 ∨ sv = 6) (hw : sw = 0 ∨ sw = 2 ∨ sw = 4 ∨ sw = 6) (hs : ss = 1 ∨ ss = 3 ∨ ss = 5) (ht : st = 1 ∨ st = 3 ∨ st = 5)
    {vw s_t vs vt ws wt : Bool} (h : okL sv sw ss st vw s_t vs vt ws wt = true) {f1 f2 f3 f4 : Nat} (h1 : f1 < 3) (h2 : f2 < 3) (h3 : f3 < 3) (h4 : f4 < 3) :
    0 ≤ ineqQ sv sw ss st vw s_t vs vt ws wt f1 f2 f3 f4 := by
  have a0 := okQ_all hv hw
  have a1 := List.all_eq_true.1 a0 ss (by rcases hs with rfl | rfl | rfl <;> decide)
  have a2 := List.all_eq_true.1 a1 st (by rcases ht with rfl | rfl | rfl <;> decide)
  have a3 := List.all_eq_true.1 a2 vw (mem_tf _)
  have a4 := List.all_eq_true.1 a3 s_t (mem_tf _)
  have a5 := List.all_eq_true.1 a4 vs (mem_tf _)
  have a6 := List.all_eq_true.1 a5 vt (mem_tf _)
  have a7 := List.all_eq_true.1 a6 ws (mem_tf _)
  have a8 := List.all_eq_true.1 a7 wt (mem_tf _)
  rw [h, Bool.not_true, Bool.false_or] at a8
  have b1 := List.all_eq_true.1 a8 f1 (mem_threeL h1)
  have b2 := List.all_eq_true.1 b1 f2 (mem_threeL h2)
  have b3 := List.all_eq_true.1 b2 f3 (mem_threeL h3)
  exact nonneg_iff (List.all_eq_true.1 b3 f4 (mem_threeL h4))

/-! ## Positions as truth values -/
theorem okT_lt {x y z : Nat} (_ : x ≠ y) (_ : y ≠ z) (_ : x ≠ z) : okT (decide (x < y)) (decide (y < z)) (decide (x < z)) = true := by
  by_cases e1 : x < y <;> by_cases e2 : y < z <;> by_cases e3 : x < z <;> simp only [okT, e1, e2, e3, decide_true, decide_false] <;> first | rfl | (exfalso; omega)
theorem okO_lt {sx sy x y : Nat} (h1 : sx + 2 ≤ sy → x < y) (h2 : sy + 2 ≤ sx → y < x) : okO sx sy (decide (x < y)) = true := by
  unfold okO
  cases e1 : Nat.ble (Nat.add sx 2) sy
  · cases e2 : Nat.ble (Nat.add sy 2) sx
    · rfl
    · have := h2 (Nat.le_of_ble_eq_true e2)
      rw [decide_eq_false (by omega : ¬ x < y)]; rfl
  · have h3 := h1 (Nat.le_of_ble_eq_true e1)
    cases e2 : Nat.ble (Nat.add sy 2) sx
    · rw [decide_eq_true h3]; rfl
    · have := h2 (Nat.le_of_ble_eq_true e2); omega
/-- the edges `x y` and `u z` alternate -/
theorem alt_eq {x y u z : Nat} (h3 : x ≠ u) (h4 : y ≠ z) (h5 : x ≠ z) (h6 : u ≠ y) :
    ((decide (y < z) == decide (z < x)) != (decide (y < u) != decide (x < u))) = decide (Alternate x y u z) := by
  have h : ∀ p, (p = true ↔ Alternate x y u z) → p = decide (Alternate x y u z) := by
    intro p e
    cases p
    · exact (decide_eq_false fun g => Bool.noConfusion (e.2 g)).symm
    · exact (decide_eq_true (e.1 rfl)).symm
  apply h
  rw [alternate_iff]
  by_cases e1 : y < z <;> by_cases e2 : z < x <;> by_cases e3 : y < u <;> by_cases e4 : x < u <;>
    simp only [e1, e2, e3, e4, decide_true, decide_false, true_and, and_true, false_and, and_false, or_true, false_or, or_false] <;> simp <;> omega

/-! ## Additional terms with equal vertices vanish -/
theorem nR_b {j i i' : Nat} {a b c d lb la : Bool} {f0 f1 f4 : Nat} (h : lb = false) : nR j i i' a b c d lb la f0 f1 f4 = false := by
  unfold nR; rw [h, Bool.false_and, Bool.false_and, Bool.and_false, Bool.and_false]
theorem nR_a {j i i' : Nat} {a b c d lb la : Bool} {f0 f1 f4 : Nat} (h : la = false) : nR j i i' a b c d lb la f0 f1 f4 = false := by
  unfold nR; rw [h, Bool.and_false, Bool.false_and, Bool.and_false, Bool.and_false]
theorem nL_b {j i i' : Nat} {a b c d lb la : Bool} {f0 f1 f4 : Nat} (h : lb = false) : nL j i i' a b c d lb la f0 f1 f4 = false := by
  unfold nL; rw [h, Bool.false_and, Bool.false_and, Bool.and_false, Bool.and_false]
theorem nL_a {j i i' : Nat} {a b c d lb la : Bool} {f0 f1 f4 : Nat} (h : la = false) : nL j i i' a b c d lb la f0 f1 f4 = false := by
  unfold nL; rw [h, Bool.and_false, Bool.false_and, Bool.and_false, Bool.and_false]
theorem dbB_same {j j' i f1 i' f4 : Nat} (h : j = j') : dbB j i f1 j' i' f4 = false := by
  unfold dbB; rw [h, Nat.beq_refl, Bool.not_true, Bool.false_and, Bool.and_false]
theorem dbB_opp {j j' i f1 f4 : Nat} (h : j < 3) (h' : j' < 3) : dbB j i f1 j' i f4 = false := by
  cases e : dbB j i f1 j' i f4
  · rfl
  · unfold dbB dbS at e
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at e
    obtain ⟨⟨⟨e1, _⟩, ⟨e2, _⟩⟩, e3, _⟩ := e
    have e1 : i = (j + 1) % 3 := beq_iff.1 e1
    have e2 : i = (j' + 1) % 3 := beq_iff.1 e2
    have : j = j' := by omega
    rw [this, Nat.beq_refl] at e3; exact Bool.noConfusion e3

theorem exS_nonneg (j i i' : Nat) (a b c d lb la : Bool) (f1 f2 f3 f4 : Nat) : 0 ≤ exS j i i' a b c d lb la f1 f2 f3 f4 := by
  have h : ∀ p : Bool, 0 ≤ wh p 1 := by intro p; cases p <;> decide
  unfold exS
  cases lb
  · exact Int.le_refl 0
  · show 0 ≤ _ + _ + _ + _
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (h _) (h _)) (h _)) (h _)
theorem exS_b {j i i' : Nat} {a b c d la : Bool} {f1 f2 f3 f4 : Nat} : exS j i i' a b c d false la f1 f2 f3 f4 = 0 := rfl
theorem exS_a {j i : Nat} {a b c d lb : Bool} {f1 f2 f3 f4 : Nat} (_hj : j < 3) : exS j i i a b c d lb false f1 f2 f3 f4 = 0 := by
  have h : ∀ d, d = 1 ∨ d = 2 → (i = j → i ≠ pl j d) ∧ (i = pl j 1 → i ≠ pl j 2) := fun d hd => by
    show (i = j → i ≠ (j + d) % 3) ∧ (i = (j + 1) % 3 → i ≠ (j + 2) % 3); omega
  unfold exS
  cases lb
  · rfl
  · rw [nR_a rfl, nL_a rfl]
    show wh _ 1 + wh _ 1 + wh _ 1 + wh _ 1 = 0
    have e1 : ((Nat.beq i j && Nat.beq f2 2) && (Nat.beq i (pl j 1) && !Nat.beq f3 0)) = false := by
      by_cases g : i = j
      · rw [beq_ne ((h 1 (Or.inl rfl)).1 g), Bool.false_and, Bool.and_false]
      · rw [beq_ne g, Bool.false_and, Bool.false_and]
    have e2 : ((Nat.beq i (pl j 1) && !Nat.beq f1 0) && (Nat.beq i (pl j 2) && Nat.beq f4 1)) = false := by
      by_cases g : i = pl j 1
      · rw [beq_ne ((h 1 (Or.inl rfl)).2 g), Bool.false_and, Bool.and_false]
      · rw [beq_ne g, Bool.false_and, Bool.false_and]
    rw [e1, e2, Bool.false_and]; rfl

section
variable {m n : Nat} (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat)
/-- the terms that belong to the edge `q p` -/
def QQ (q : Fin n) (p : Fin m) (w : Fin n) (t : Fin m) : Int :=
  psi (gb sb q) (gb sb w) (ga sa p) (ga sa t) (LB D sb w q) (LB D sb q w) (LA D sa t p) (LA D sa p t) (off D sb sa q p) (off D sb sa w t) (off D sb sa w p) (off D sb sa q t)
    (IV D sb sa q p) (IV D sb sa w t) (IV D sb sa w p) (IV D sb sa q t)
/-- the pair of the edges `v s` and `w t` needs a correction term -/
def DX (v : Fin n) (s : Fin m) (w : Fin n) (t : Fin m) : Bool := dbX (gb sb v) (ga sa s) (off D sb sa v s) (gb sb w) (ga sa t) (off D sb sa w t)
/-- both edges are wrong edges between opposite groups, on the same page and in different groups -/
def DP (v : Fin n) (s : Fin m) (w : Fin n) (t : Fin m) : Bool := dbB (gb sb v) (ga sa s) (off D sb sa v s) (gb sb w) (ga sa t) (off D sb sa w t)
/-- the outer edge between two neighbouring groups `B_j`, `A_j` has another page than the two edges at its ends -/
def SR (v w : Fin n) (s t : Fin m) : Bool :=
  nR (gb sb v) (ga sa s) (ga sa t) (IV D sb sa v s) (IV D sb sa v t) (IV D sb sa w s) (IV D sb sa w t) (LB D sb v w) (LA D sa s t) (off D sb sa v t) (off D sb sa v s) (off D sb sa w t)
/-- the outer edge between two neighbouring groups `A_i`, `B_{i+1}` has another page than the two edges at its ends -/
def SL (v w : Fin n) (s t : Fin m) : Bool :=
  nL (gb sb v) (ga sa s) (ga sa t) (IV D sb sa v s) (IV D sb sa v t) (IV D sb sa w s) (IV D sb sa w t) (LB D sb v w) (LA D sa s t) (off D sb sa w s) (off D sb sa v s) (off D sb sa w t)
/-- further additional terms -/
def EX (v w : Fin n) (s t : Fin m) : Int :=
  exS (gb sb v) (ga sa s) (ga sa t) (IV D sb sa v s) (IV D sb sa v t) (IV D sb sa w s) (IV D sb sa w t) (LB D sb v w) (LA D sa s t) (off D sb sa v s) (off D sb sa v t) (off D sb sa w s) (off D sb sa w t)
/-- pairs of vertices with the same letter in the word of `v, w` -/
def CB (v w : Fin n) (s t : Fin m) : Int := ne s t * bi (Nat.beq (WB D sb sa v w s) (WB D sb sa v w t))
/-- pairs of vertices with the same letter in the word of `s, t` -/
def CA (v w : Fin n) (s t : Fin m) : Int := ne v w * bi (Nat.beq (WA D sb sa s t v) (WA D sb sa s t w))

variable {D sb sa}
theorem page_eq (ha : ∀ s, ga sa s < 3) (v : Fin n) (s : Fin m) : pgS (gb sb v) (ga sa s) (off D sb sa v s) = (D.page s v).val := by
  show ((gb sb v + ga sa s) + off D sb sa v s) % 3 = _
  have h1 := gb_lt sb v
  have h2 := ha s
  have h3 := (D.page s v).isLt
  unfold off; omega
theorem cross_eq (ha : ∀ s, ga sa s < 3) {v w : Fin n} (hv : v ≠ w) {s t : Fin m} (hs : s ≠ t) :
    bi (((decide (D.b v < D.b w) == decide (D.b w < D.a s)) != (decide (D.b v < D.a t) != decide (D.a s < D.a t))) &&
      Nat.beq (pgS (gb sb v) (ga sa s) (off D sb sa v s)) (pgS (gb sb w) (ga sa t) (off D sb sa w t))) = kr D s t v w := by
  rw [page_eq ha, page_eq ha, alt_eq (fun e => hs (D.a_inj _ _ e)) (fun e => hv (D.b_inj _ _ e)) (D.ab s w) (D.ab t v)]
  unfold kr ch
  by_cases h : (D.page s v).val = (D.page t w).val
  · by_cases g : Alternate (D.a s) (D.b v) (D.a t) (D.b w)
    · rw [ite_eq_left ⟨h, g⟩, h, Nat.beq_refl, decide_eq_true g]; rfl
    · rw [ite_eq_right fun e => g e.2, decide_eq_false g]; rfl
  · rw [ite_eq_right fun e => h e.1, beq_ne h, Bool.and_false]; rfl
/-- **The local inequality with additional terms.** -/
theorem pointQ (rb : ∀ v, sb v = 0 ∨ sb v = 2 ∨ sb v = 4 ∨ sb v = 6) (ra : ∀ s, sa s = 1 ∨ sa s = 3 ∨ sa s = 5)
    (obb : ∀ v w, sb v + 2 ≤ sb w → D.b v < D.b w) (oaa : ∀ s t, sa s + 2 ≤ sa t → D.a s < D.a t)
    (oba : ∀ v s, sb v + 2 ≤ sa s → D.b v < D.a s) (oab : ∀ v s, sa s + 2 ≤ sb v → D.a s < D.b v)
    {v w : Fin n} (hv : v ≠ w) {s t : Fin m} (hs : s ≠ t) :
    0 ≤ kr D s t v w + kr D t s v w + (bi (LB D sb v w) + bi (LB D sb w v)) * (bi (LA D sa s t) + bi (LA D sa t s))
      - bi (LB D sb v w) * bi (Nat.beq (WB D sb sa v w s) (WB D sb sa v w t)) - bi (LB D sb w v) * bi (Nat.beq (WB D sb sa w v s) (WB D sb sa w v t))
      - bi (LA D sa s t) * bi (Nat.beq (WA D sb sa s t v) (WA D sb sa s t w)) - bi (LA D sa t s) * bi (Nat.beq (WA D sb sa t s v) (WA D sb sa t s w))
      - (QQ D sb sa v s w t + QQ D sb sa v t w s + QQ D sb sa w s v t + QQ D sb sa w t v s)
      + 2 * bi (DX D sb sa v s w t) + 2 * bi (DX D sb sa v t w s) - bi (DP D sb sa v s w t) - bi (DP D sb sa v t w s)
      - (bi (SR D sb sa v w s t) + bi (SR D sb sa v w t s) + bi (SR D sb sa w v s t) + bi (SR D sb sa w v t s))
      - (bi (SL D sb sa v w s t) + bi (SL D sb sa v w t s) + bi (SL D sb sa w v s t) + bi (SL D sb sa w v t s))
      - (EX D sb sa v w s t + EX D sb sa v w t s + EX D sb sa w v s t + EX D sb sa w v t s) := by
  have nb : D.b v ≠ D.b w := fun e => hv (D.b_inj _ _ e)
  have na : D.a s ≠ D.a t := fun e => hs (D.a_inj _ _ e)
  have ha : ∀ s, ga sa s < 3 := by intro s; unfold ga; have := ra s; omega
  have ok : okL (sb v) (sb w) (sa s) (sa t) (decide (D.b v < D.b w)) (decide (D.a s < D.a t)) (decide (D.b v < D.a s)) (decide (D.b v < D.a t)) (decide (D.b w < D.a s)) (decide (D.b w < D.a t)) = true := by
    unfold okL
    rw [okO_lt (obb v w) (obb w v), okO_lt (oaa s t) (oaa t s), okO_lt (oba v s) (oab v s), okO_lt (oba v t) (oab v t), okO_lt (oba w s) (oab w s), okO_lt (oba w t) (oab w t),
      okT_lt nb (D.ab s w).symm (D.ab s v).symm, okT_lt nb (D.ab t w).symm (D.ab t v).symm, okT_lt (D.ab s v).symm na (D.ab t v).symm, okT_lt (D.ab s w).symm na (D.ab t w).symm]
    rfl
  have c1 := cross_eq (D := D) (sb := sb) ha hv hs
  have c2 := cross_eq (D := D) (sb := sb) ha hv hs.symm
  have e : (decide (D.b v < D.a s) != decide (D.a t < D.a s)) = (decide (D.b v < D.a s) == decide (D.a s < D.a t)) := by
    rw [← not_lt na]; cases decide (D.b v < D.a s) <;> cases decide (D.a s < D.a t) <;> rfl
  rw [e] at c2
  have h : 0 ≤ bi (((decide (D.b v < D.b w) == decide (D.b w < D.a s)) != (decide (D.b v < D.a t) != decide (D.a s < D.a t))) &&
          Nat.beq (pgS (gb sb v) (ga sa s) (off D sb sa v s)) (pgS (gb sb w) (ga sa t) (off D sb sa w t)))
      + bi (((decide (D.b v < D.b w) == decide (D.b w < D.a t)) != (decide (D.b v < D.a s) == decide (D.a s < D.a t))) &&
          Nat.beq (pgS (gb sb v) (ga sa t) (off D sb sa v t)) (pgS (gb sb w) (ga sa s) (off D sb sa w s)))
      + (bi (LB D sb v w) + bi (lefB (sb w) (sb v) (!decide (D.b v < D.b w)))) * (bi (LA D sa s t) + bi (lefA (sa t) (sa s) (!decide (D.a s < D.a t))))
      - bi (LB D sb v w && Nat.beq (WB D sb sa v w s) (WB D sb sa v w t)) - bi (lefB (sb w) (sb v) (!decide (D.b v < D.b w)) && Nat.beq (WB D sb sa w v s) (WB D sb sa w v t))
      - bi (LA D sa s t && Nat.beq (WA D sb sa s t v) (WA D sb sa s t w)) - bi (lefA (sa t) (sa s) (!decide (D.a s < D.a t)) && Nat.beq (WA D sb sa t s v) (WA D sb sa t s w))
      - (psi (gb sb v) (gb sb w) (ga sa s) (ga sa t) (lefB (sb w) (sb v) (!decide (D.b v < D.b w))) (LB D sb v w) (lefA (sa t) (sa s) (!decide (D.a s < D.a t))) (LA D sa s t)
            (off D sb sa v s) (off D sb sa w t) (off D sb sa w s) (off D sb sa v t) (IV D sb sa v s) (IV D sb sa w t) (IV D sb sa w s) (IV D sb sa v t)
        + psi (gb sb v) (gb sb w) (ga sa t) (ga sa s) (lefB (sb w) (sb v) (!decide (D.b v < D.b w))) (LB D sb v w) (LA D sa s t) (lefA (sa t) (sa s) (!decide (D.a s < D.a t)))
            (off D sb sa v t) (off D sb sa w s) (off D sb sa w t) (off D sb sa v s) (IV D sb sa v t) (IV D sb sa w s) (IV D sb sa w t) (IV D sb sa v s)
        + psi (gb sb w) (gb sb v) (ga sa s) (ga sa t) (LB D sb v w) (lefB (sb w) (sb v) (!decide (D.b v < D.b w))) (lefA (sa t) (sa s) (!decide (D.a s < D.a t))) (LA D sa s t)
            (off D sb sa w s) (off D sb sa v t) (off D sb sa v s) (off D sb sa w t) (IV D sb sa w s) (IV D sb sa v t) (IV D sb sa v s) (IV D sb sa w t)
        + psi (gb sb w) (gb sb v) (ga sa t) (ga sa s) (LB D sb v w) (lefB (sb w) (sb v) (!decide (D.b v < D.b w))) (LA D sa s t) (lefA (sa t) (sa s) (!decide (D.a s < D.a t)))
            (off D sb sa w t) (off D sb sa v s) (off D sb sa v t) (off D sb sa w s) (IV D sb sa w t) (IV D sb sa v s) (IV D sb sa v t) (IV D sb sa w s))
      + wh (DX D sb sa v s w t) 2 + wh (DX D sb sa v t w s) 2 - bi (DP D sb sa v s w t) - bi (DP D sb sa v t w s)
      - (bi (nR (gb sb v) (ga sa s) (ga sa t) (IV D sb sa v s) (IV D sb sa v t) (IV D sb sa w s) (IV D sb sa w t) (LB D sb v w) (LA D sa s t) (off D sb sa v t) (off D sb sa v s) (off D sb sa w t))
        + bi (nR (gb sb v) (ga sa t) (ga sa s) (IV D sb sa v t) (IV D sb sa v s) (IV D sb sa w t) (IV D sb sa w s) (LB D sb v w) (lefA (sa t) (sa s) (!decide (D.a s < D.a t))) (off D sb sa v s) (off D sb sa v t) (off D sb sa w s))
        + bi (nR (gb sb w) (ga sa s) (ga sa t) (IV D sb sa w s) (IV D sb sa w t) (IV D sb sa v s) (IV D sb sa v t) (lefB (sb w) (sb v) (!decide (D.b v < D.b w))) (LA D sa s t) (off D sb sa w t) (off D sb sa w s) (off D sb sa v t))
        + bi (nR (gb sb w) (ga sa t) (ga sa s) (IV D sb sa w t) (IV D sb sa w s) (IV D sb sa v t) (IV D sb sa v s) (lefB (sb w) (sb v) (!decide (D.b v < D.b w))) (lefA (sa t) (sa s) (!decide (D.a s < D.a t))) (off D sb sa w s) (off D sb sa w t) (off D sb sa v s)))
      - (bi (nL (gb sb v) (ga sa s) (ga sa t) (IV D sb sa v s) (IV D sb sa v t) (IV D sb sa w s) (IV D sb sa w t) (LB D sb v w) (LA D sa s t) (off D sb sa w s) (off D sb sa v s) (off D sb sa w t))
        + bi (nL (gb sb v) (ga sa t) (ga sa s) (IV D sb sa v t) (IV D sb sa v s) (IV D sb sa w t) (IV D sb sa w s) (LB D sb v w) (lefA (sa t) (sa s) (!decide (D.a s < D.a t))) (off D sb sa w t) (off D sb sa v t) (off D sb sa w s))
        + bi (nL (gb sb w) (ga sa s) (ga sa t) (IV D sb sa w s) (IV D sb sa w t) (IV D sb sa v s) (IV D sb sa v t) (lefB (sb w) (sb v) (!decide (D.b v < D.b w))) (LA D sa s t) (off D sb sa v s) (off D sb sa w s) (off D sb sa v t))
        + bi (nL (gb sb w) (ga sa t) (ga sa s) (IV D sb sa w t) (IV D sb sa w s) (IV D sb sa v t) (IV D sb sa v s) (lefB (sb w) (sb v) (!decide (D.b v < D.b w))) (lefA (sa t) (sa s) (!decide (D.a s < D.a t))) (off D sb sa v t) (off D sb sa w t) (off D sb sa v s)))
      - (exS (gb sb v) (ga sa s) (ga sa t) (IV D sb sa v s) (IV D sb sa v t) (IV D sb sa w s) (IV D sb sa w t) (LB D sb v w) (LA D sa s t) (off D sb sa v s) (off D sb sa v t) (off D sb sa w s) (off D sb sa w t)
        + exS (gb sb v) (ga sa t) (ga sa s) (IV D sb sa v t) (IV D sb sa v s) (IV D sb sa w t) (IV D sb sa w s) (LB D sb v w) (lefA (sa t) (sa s) (!decide (D.a s < D.a t))) (off D sb sa v t) (off D sb sa v s) (off D sb sa w t) (off D sb sa w s)
        + exS (gb sb w) (ga sa s) (ga sa t) (IV D sb sa w s) (IV D sb sa w t) (IV D sb sa v s) (IV D sb sa v t) (lefB (sb w) (sb v) (!decide (D.b v < D.b w))) (LA D sa s t) (off D sb sa w s) (off D sb sa w t) (off D sb sa v s) (off D sb sa v t)
        + exS (gb sb w) (ga sa t) (ga sa s) (IV D sb sa w t) (IV D sb sa w s) (IV D sb sa v t) (IV D sb sa v s) (lefB (sb w) (sb v) (!decide (D.b v < D.b w))) (lefA (sa t) (sa s) (!decide (D.a s < D.a t))) (off D sb sa w t) (off D sb sa w s) (off D sb sa v t) (off D sb sa v s)) :=
    ineqQ_nonneg (rb v) (rb w) (ra s) (ra t) ok (off_lt D sb sa v s) (off_lt D sb sa v t) (off_lt D sb sa w s) (off_lt D sb sa w t)
  rw [c1, c2, LB_rev hv, LA_rev hs, wh_bi, wh_bi, bi_and, bi_and, bi_and, bi_and] at h
  exact h
end
end BookCrossing.Stable
