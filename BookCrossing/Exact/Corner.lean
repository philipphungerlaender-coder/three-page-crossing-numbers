import BookCrossing.Exact.Finish
import BookCrossing.Exact.Letters
/-!
# The special edge next to a group with slack

Let `m % 3 = n % 3 = 1`. The groups `A_c`, `B_{c+1}`, `B_{c+2}` have `a - 2`, `b - 1`, `b - 1` vertices and the other three groups `a`, `a`, `b`.
A wrong edge between the first vertices of `B_{c+1}` and `A_{c+2}` would save `b - 1` crossings if every vertex of `A_{c+2}` could use the missing vertex of `B_{c+1}`. But then either the words of these vertices cost something,
or the first vertex `p` of `A_{c+2}` has an edge with the page `f = 2` to a vertex of `B_c`, and this costs something for every other vertex of `B_c`.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

/-- no vertex is missing in the opposite group, and there are wrong edges in both directions -/
theorem cost_zero {x y E F : Int} (hx : 1 ≤ x) (hy : 1 ≤ y) : 4 ≤ cost 0 x y E F := by
  have h := Int.mul_le_mul hx hy (by omega) (by omega)
  unfold cost
  rw [pos_of_nonneg (by omega : 0 ≤ y - 0), pos_of_nonneg (by omega : 0 ≤ x - 0), pos_of_neg (by omega : 0 - y ≤ 0), pos_of_neg (by omega : 0 - x ≤ 0)]
  grind
/-- one vertex is missing in the opposite group, and the wrong edges do not make up for it exactly -/
theorem cost_one {x y E F : Int} (hx : 0 ≤ x) (hE : 1 ≤ E) (hF : 0 ≤ F) (h : y = 0 ∨ 1 ≤ x ∧ 1 ≤ y) : 4 ≤ cost 1 x y E F := by
  rcases h with rfl | ⟨h1, h2⟩
  · have g := gap (by decide : (0 : Int) ≤ 1) hx (Int.le_refl 0)
    have f := Int.mul_nonneg hF (pos_nonneg (1 - x))
    unfold cost
    rw [show pos (1 - 0) = 1 from rfl]; omega
  · have h := Int.mul_le_mul h1 h2 (by omega) (by omega)
    unfold cost
    rw [pos_of_nonneg (by omega : 0 ≤ y - 1), pos_of_nonneg (by omega : 0 ≤ x - 1), pos_of_neg (by omega : 1 - y ≤ 0), pos_of_neg (by omega : 1 - x ≤ 0)]
    grind

section
variable {m n L a b : Nat} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat}
/-- a pair in the group `B_c` costs something if the right vertex has no edge with the page `f = 1` to the left neighbour, or one with `f = 2` -/
theorem Close.kb_corner (h : Close L a b D sb sa) (hm : m + 2 = 3 * a) (hX : excess (ga sa) a = 0) {c : Nat} (t0 : dev (ga sa) a c = -2) (t1 : dev (ga sa) a (pl c 1) = 0)
    {v w : Fin n} (r : LB D sb v w = true) (hw : gb sb w = c) (hd : lam' (gb sb) (ga sa) (off D sb sa) w = 0 ∨ 1 ≤ lam (gb sb) (ga sa) (off D sb sa) w) : 4 ≤ KB a D sb sa v w := by
  have ob := ord_b (D := D) h.rb
  have g : gb sb v = c := (ob.grp v w r).trans hw
  rcases hd with hd | hd
  · exact h.kb_four hX r (Or.inl ⟨by rw [g]; exact t0, hd⟩)
  · obtain ⟨_, g1, _⟩ := letters_b h.ga_lt ob r
    have ws := size_sum (J := WB D sb sa v w) fun s => pl_lt _ _
    have ev := edges_b (J := gb sb) (I := ga sa) (f := off D sb sa) v
    have E0 := eb_nonneg (OL (gb sb) (ga sa) (off D sb sa)) v
    have F0 := eb_nonneg (OR (gb sb) (ga sa) (off D sb sa)) w
    have o0 := others_nonneg a (gs (WB D sb sa v w) 0) (gs (WB D sb sa v w) 2)
    unfold KB
    rw [g] at g1 ⊢
    rw [t1]
    rcases (by omega : rho (gb sb) (ga sa) (off D sb sa) v = 0 ∨ 1 ≤ rho (gb sb) (ga sa) (off D sb sa) v) with z | z
    · have c0 := cost_nonneg (t := -0) (by decide) ev.1 (by omega : 0 ≤ lam (gb sb) (ga sa) (off D sb sa) w) E0 F0
      have := others_four (a := a) (g := gs (WB D sb sa v w) 0) (g' := gs (WB D sb sa v w) 2) (by unfold dev at t1; omega)
      omega
    · have := cost_zero (E := eb (OL (gb sb) (ga sa) (off D sb sa)) v) (F := eb (OR (gb sb) (ga sa) (off D sb sa)) w) z hd
      rw [Int.neg_zero]; omega
/-- a pair in the group `A_i` whose left vertex has a wrong edge to the opposite group costs something if this vertex has no edge with the page `f = 2` to the right neighbour, or one with `f = 1` -/
theorem Close.ka_corner (h : Close L a b D sb sa) {i : Nat} (u0 : dev (gb sb) b i = -1) (u2 : dev (gb sb) b (pl i 2) = -1) {s t : Fin m} (r : LA D sa s t = true) (hs : ga sa s = i)
    (hE : 1 ≤ ea (OL (gb sb) (ga sa) (off D sb sa)) s) (hd : mu' (gb sb) (ga sa) (off D sb sa) s = 0 ∨ 1 ≤ mu (gb sb) (ga sa) (off D sb sa) s) : 4 ≤ KA b D sb sa s t := by
  have oa := ord_a (D := D) h.ra
  obtain ⟨g0, _, _⟩ := letters_a (sb := sb) h.ga_lt oa r
  have ye := yl_eq (off_lt D sb sa) (J := gb sb) (I := ga sa) t
  have es := edges_a (J := gb sb) (I := ga sa) (f := off D sb sa) s
  have et := edges_a (J := gb sb) (I := ga sa) (f := off D sb sa) t
  have F0 := ea_nonneg (OR (gb sb) (ga sa) (off D sb sa)) t
  have o0 := others_nonneg b (gs (WA D sb sa s t) 0) (gs (WA D sb sa s t) 1)
  unfold KA
  rw [hs] at g0 ⊢
  rw [u2, show (- -1 : Int) = 1 from rfl]
  by_cases z : sig (gb sb) (ga sa) (off D sb sa) t = 0 ∨ 1 ≤ mu (gb sb) (ga sa) (off D sb sa) s ∧ 1 ≤ sig (gb sb) (ga sa) (off D sb sa) t
  · have := cost_one es.1 hE F0 z; omega
  · have c0 := cost_nonneg (by decide : (0 : Int) ≤ 1) es.1 et.2.2.1 (by omega : 0 ≤ ea (OL (gb sb) (ga sa) (off D sb sa)) s) F0
    have := others_four (a := b) (g := gs (WA D sb sa s t) 0) (g' := gs (WA D sb sa s t) 1) (Or.inl (by unfold dev at u0; omega))
    omega

/-- **What is left over at the special edge next to a group with slack.** -/
theorem Close.corner_slack (h : Close L a b D sb sa) (hm : m + 2 = 3 * a) (hX : excess (ga sa) a = 0) (hY : excess (gb sb) b = 0) (hI : ∀ q p, IV D sb sa q p = false) {c : Nat} (hc : c < 3)
    (t0 : dev (ga sa) a c = -2) (t1 : dev (ga sa) a (pl c 1) = 0) (t2 : dev (ga sa) a (pl c 2) = 0) (u0 : dev (gb sb) b c = 0) (u1 : dev (gb sb) b (pl c 1) = -1) (u2 : dev (gb sb) b (pl c 2) = -1)
    {q : Fin n} {p : Fin m} (r : OL (gb sb) (ga sa) (off D sb sa) q p = true) (hp : ga sa p = pl c 2) (lp : lf (LA D sa) p = 0) {g : Int} (g1 : g ≤ a - 1) (g2 : g ≤ b - 1) : 4 * g ≤ slack a b D sb sa := by
  have ob := ord_b (D := D) h.rb
  have oa := ord_a (D := D) h.ra
  have pp := pl_12 hc
  have hE : 1 ≤ ea (OL (gb sb) (ga sa) (off D sb sa)) p := ex_su (P := fun q => OL (gb sb) (ga sa) (off D sb sa) q p) r
  obtain ⟨sB, sA, s1, s2⟩ := slack_parts (D := D) hX hY
  unfold slack
  by_cases case1 : mu' (gb sb) (ga sa) (off D sb sa) p = 0 ∨ 1 ≤ mu (gb sb) (ga sa) (off D sb sa) p
  · -- the words of the vertices in `A_{c+2}`
    have k1 := su_ge (F := fun s => su fun t => bi (LA D sa s t) * KA b D sb sa s t) (fun s => su_nonneg fun t => Int.mul_nonneg (bi_nonneg _) (ka_nonneg hY s t)) p
    have k2 : rg (LA D sa) p * 4 ≤ su fun t => bi (LA D sa p t) * KA b D sb sa p t := by
      unfold rg
      rw [← su_smul']
      exact su_le fun t => bi_mul_le fun r => h.ka_corner (i := pl c 2) u2 (by rw [pp.2.2.2]; exact u1) r hp hE case1
    have sz := oa.size p
    rw [hp] at sz
    unfold dev at t2
    omega
  · -- the vertices of `B_c`
    have ep := edges_a (J := gb sb) (I := ga sa) (f := off D sb sa) p
    obtain ⟨y1, hy1⟩ := su_exists (P := fun w => Nat.beq (gb sb w) (pl (ga sa p) 1) && Nat.beq (off D sb sa w p) 2) (by unfold mu' at ep case1; omega)
    have hy1 := Bool.and_eq_true_iff.1 hy1
    have j1 : gb sb y1 = c := by rw [beq_iff.1 hy1.1, hp, pp.2.2.1]
    have f1 := beq_iff.1 hy1.2
    -- no edge between `p` and `B_c` has the page `f = 1`
    have no1 : ∀ w, gb sb w = c → off D sb sa w p ≠ 1 := fun w hw r => by
      have := ex_su (P := fun w => Nat.beq (gb sb w) (pl (ga sa p) 1) && Nat.beq (off D sb sa w p) 1) (w := w) (by rw [Bool.and_eq_true]; exact ⟨beq_iff.2 (by rw [hw, hp, pp.2.2.1]), beq_iff.2 r⟩)
      unfold mu at case1; omega
    -- the cost of a vertex `y`
    have key : ∀ y, 4 * bi (LB D sb y1 y) + 4 * (bi (decide (y1 = y)) * lf (LB D sb) y) ≤ (su fun v => bi (LB D sb v y) * KB a D sb sa v y) + 4 * su fun v => su fun s => su fun t => bi (SL D sb sa v y s t) := by
      intro y
      have z1 : 0 ≤ su fun v => su fun s => su fun t => bi (SL D sb sa v y s t) := su_nonneg fun v => su_nonneg fun s => su_nonneg fun t => bi_nonneg _
      have nn : ∀ v, 0 ≤ bi (LB D sb v y) * KB a D sb sa v y := fun v => Int.mul_nonneg (bi_nonneg _) (kb_nonneg hX v y)
      by_cases r : y1 = y
      · subst r
        rw [ob.irr, bi_false (p := false) rfl, bi_true (decide_eq_true rfl)]
        have words : lf (LB D sb) y1 * 4 ≤ su fun v => bi (LB D sb v y1) * KB a D sb sa v y1 := by
          unfold lf
          rw [← su_smul']
          exact su_le fun v => bi_mul_le fun r => h.kb_corner hm hX t0 t1 r j1 (Or.inr (ex_su (P := fun t => Nat.beq (ga sa t) (pl (gb sb y1) 2) && Nat.beq (off D sb sa y1 t) 2) (w := p) (by rw [Bool.and_eq_true]; exact ⟨beq_iff.2 (by rw [hp, j1]), hy1.2⟩)))
        omega
      · rw [bi_false (decide_eq_false r), Int.zero_mul]
        cases r2 : LB D sb y1 y
        · have := su_nonneg nn
          rw [bi_false (p := false) rfl]; omega
        · rw [bi_true (p := true) rfl]
          have hy : gb sb y = c := by rw [← ob.grp y1 y r2, j1]
          have ey := edges_b (J := gb sb) (I := ga sa) (f := off D sb sa) y
          by_cases hd : lam' (gb sb) (ga sa) (off D sb sa) y = 0 ∨ 1 ≤ lam (gb sb) (ga sa) (off D sb sa) y
          · have k1 := h.kb_corner hm hX t0 t1 r2 hy hd
            have k2 := su_ge nn y1
            rw [r2, bi_true (p := true) rfl] at k2
            omega
          · obtain ⟨s, hs⟩ := su_exists (P := fun t => Nat.beq (ga sa t) (pl (gb sb y) 2) && Nat.beq (off D sb sa y t) 1) (by unfold lam' at ey hd; omega)
            have hs := Bool.and_eq_true_iff.1 hs
            have is : ga sa s = pl c 2 := by rw [beq_iff.1 hs.1, hy]
            have fs := beq_iff.1 hs.2
            -- the edge between `p` and `y` is normal
            have fp : off D sb sa y p = 0 := by
              have x1 := no1 y hy
              have x2 : off D sb sa y p ≠ 2 := fun x => by
                have := ex_su (P := fun t => Nat.beq (ga sa t) (pl (gb sb y) 2) && Nat.beq (off D sb sa y t) 2) (w := p) (by rw [Bool.and_eq_true]; exact ⟨beq_iff.2 (by rw [hp, hy]), beq_iff.2 x⟩)
                unfold lam at hd; omega
              have := off_lt D sb sa y p; omega
            have ps : LA D sa p s = true := by
              rcases oa.tot p s (by rw [hp, is]) with x | x | x
              · subst x; omega
              · exact x
              · have : 1 ≤ lf (LA D sa) p := ex_su (P := fun t => LA D sa t p) x
                omega
            have one : SL D sb sa y1 y p s = true := by
              unfold SL nL nov slk
              rw [r2, ps, hI, hI, hI, hI, j1, hp, is, f1, fp, fs, pp.2.2.1, Nat.beq_refl]; rfl
            have k1 := su_ge (F := fun t => bi (SL D sb sa y1 y p t)) (fun _ => bi_nonneg _) s
            have k2 := su_ge (F := fun s => su fun t => bi (SL D sb sa y1 y s t)) (fun _ => su_nonneg fun _ => bi_nonneg _) p
            have k3 := su_ge (F := fun v => su fun s => su fun t => bi (SL D sb sa v y s t)) (fun _ => su_nonneg fun _ => su_nonneg fun _ => bi_nonneg _) y1
            have := su_nonneg nn
            rw [bi_true one] at k1
            omega
    have total := su_le key
    rw [su_add, su_add, su_smul, su_smul, su_smul, su_eq y1 fun y => lf (LB D sb) y] at total
    have e1 : (su fun y => su fun v => bi (LB D sb v y) * KB a D sb sa v y) = su fun v => su fun w => bi (LB D sb v w) * KB a D sb sa v w := su_comm fun y v => bi (LB D sb v y) * KB a D sb sa v y
    have e2 : (su fun y => su fun v => su fun s => su fun t => bi (SL D sb sa v y s t)) = Q4 fun v w s t => bi (SL D sb sa v w s t) := su_comm fun y v => su fun s => su fun t => bi (SL D sb sa v y s t)
    have e3 : (su fun y => bi (LB D sb y1 y)) = rg (LB D sb) y1 := rfl
    have sz := ob.size y1
    rw [j1] at sz
    rw [e1, e2, e3] at total
    unfold dev at u0
    omega
end
end BookCrossing.Stable
