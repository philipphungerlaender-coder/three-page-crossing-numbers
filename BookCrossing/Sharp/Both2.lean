import BookCrossing.Sharp.Both
/-!
# The lower bound if two vertices are missing in the same group of each part, or in no group
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

theorem corner_low {a b h0 h1 e1 e2 : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) (h0' : h0 ≤ 0) (h1' : h1 ≤ 0) (h1'' : -2 ≤ h1) (e1' : e1 ≤ 0) (e2' : e2 ≤ 0) (e2'' : -2 ≤ e2) : -(a + b + 1) ≤ corner a b h0 h1 e1 e2 := by
  rw [corner_eq]
  have p1 := Int.mul_nonneg hb (by omega : 0 ≤ e2 + 1 + 1)
  have p2 := Int.mul_nonneg ha (by omega : 0 ≤ h1 + 1 + 1)
  have p3 := mul_np h1' e2'
  have p4 := mul_np e1' h0'
  grind

section
variable {m n L a b : Nat} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat}
/-- a lower bound for the values of all wrong edges -/
theorem edges_low (O : Fin n → Fin m → Bool) (V : Fin n → Fin m → Int) {s : Int} (h : ∀ q p, O q p = true → s ≤ V q p) : s * ct O ≤ su fun q => su fun p => bi (O q p) * V q p := by
  unfold ct
  rw [← su_smul]
  refine su_le fun q => ?_
  rw [← su_smul]
  refine su_le fun p => ?_
  rw [Int.mul_comm]
  exact bi_mul_le fun r => h q p r
theorem ct_types : ct (OL (gb sb) (ga sa) (off D sb sa)) + ct (OR (gb sb) (ga sa) (off D sb sa)) = MM D sb sa := by
  unfold ct MM
  rw [← su_add]
  refine su_congr fun q => ?_
  rw [← su_add]
  exact su_congr fun p => (op_types q p).symm

/-- all wrong edges between opposite groups together -/
theorem NearAny.edges_low (h : NearAny L a b D sb sa) (hL : 1000 ≤ L) (hm2 : 3 * a ≤ m + 2) (hn2 : 3 * b ≤ n + 2) (ha : 100 ≤ a) (hb : 100 ≤ b) (hX : excess (ga sa) a = 0) (hY : excess (gb sb) b = 0)
    {C s : Int} (hM : MM D sb sa ≤ C) (hs : 0 ≤ s) (sa' : 4 * (a : Int) ≤ s * L) (sb' : 4 * (b : Int) ≤ s * L) (sa3 : s + 3 ≤ a) (sb3 : s + 3 ≤ b) :
    -((a + b + 1) * C) ≤ (su fun q => su fun p => bi (OL (gb sb) (ga sa) (off D sb sa) q p) * GL a b D sb sa q p) + su fun q => su fun p => bi (OR (gb sb) (ga sa) (off D sb sa) q p) * GR a b D sb sa q p := by
  have ej := fun j (hj : j < 3) => dev_two h.ga_lt hX hm2 hj
  have ej' := fun j (hj : j < 3) => dev_neg hX hj
  have hj := fun j (hj : j < 3) => dev_two (gb_lt sb) hY hn2 hj
  have hj' := fun j (hj : j < 3) => dev_neg hY hj
  have v1 := BookCrossing.Stable.edges_low (OL (gb sb) (ga sa) (off D sb sa)) (GL a b D sb sa) (s := -((a : Int) + b + 1)) fun q p r => by
    have k := corner_low (a := a) (b := b) (by omega) (by omega) (hj' _ (gb_lt sb q)) (hj' _ (pl_lt (gb sb q) 1)) (hj _ (pl_lt (gb sb q) 1)) (ej' _ (pl_lt (gb sb q) 1)) (ej' _ (pl_lt (gb sb q) 2)) (ej _ (pl_lt (gb sb q) 2))
    rcases Int.le_total (a : Int) b with g | g
    · rcases h.GL_ge hL hm2 hn2 ha hb hX hY hs sa' sb' sa3 sb3 (Int.le_refl _) g q p r with x | x <;> omega
    · rcases h.GL_ge hL hm2 hn2 ha hb hX hY hs sa' sb' sa3 sb3 g (Int.le_refl _) q p r with x | x <;> omega
  have v2 := BookCrossing.Stable.edges_low (OR (gb sb) (ga sa) (off D sb sa)) (GR a b D sb sa) (s := -((a : Int) + b + 1)) fun q p r => by
    have k := corner_low (a := a) (b := b) (by omega) (by omega) (hj' _ (gb_lt sb q)) (hj' _ (pl_lt (gb sb q) 2)) (hj _ (pl_lt (gb sb q) 2)) (ej' _ (pl_lt (gb sb q) 1)) (ej' _ (gb_lt sb q)) (ej _ (gb_lt sb q))
    rcases Int.le_total (a : Int) b with g | g
    · rcases h.GR_ge hL hm2 hn2 ha hb hX hY hs sa' sb' sa3 sb3 (Int.le_refl _) g q p r with x | x <;> omega
    · rcases h.GR_ge hL hm2 hn2 ha hb hX hY hs sa' sb' sa3 sb3 g (Int.le_refl _) q p r with x | x <;> omega
  have t := ct_types (D := D) (sb := sb) (sa := sa)
  have u := Int.mul_le_mul_of_nonneg_left (by omega : ct (OL (gb sb) (ga sa) (off D sb sa)) + ct (OR (gb sb) (ga sa) (off D sb sa)) ≤ C) (by omega : 0 ≤ (a : Int) + b + 1)
  rw [Int.neg_mul] at v1 v2
  rw [Int.mul_add] at u
  omega

/-- **The lower bound if two vertices are missing in the same group of each part.** -/
theorem NearAny.both (h : NearAny L a b D sb sa) (hL : 1000 ≤ L) (hm2 : 3 * a ≤ m + 2) (hn2 : 3 * b ≤ n + 2) (ha : 1000 ≤ a) (hb : 1000 ≤ b) (hX : excess (ga sa) a = 0) (hY : excess (gb sb) b = 0)
    {C s : Int} (hM : MM D sb sa ≤ C) (hI : ∀ q p, IV D sb sa q p = false) (hs : 0 ≤ s) (sa' : 4 * (a : Int) ≤ s * L) (sb' : 4 * (b : Int) ≤ s * L) (sa3 : s + 3 ≤ a) (sb3 : s + 3 ≤ b)
    {i j : Nat} (hi : i < 3) (hj : j < 3) (ei : dev (ga sa) a i = -2) (ej : dev (gb sb) b j = -2)
    (k1 : 1000 * ((a + b + 1) * C + KC C) ≤ (a : Int) * a) (k2 : 1000 * ((a + b + 1) * C + KC C) ≤ (b : Int) * b) (k3 : 1000 * ((a + b + 1) * C + KC C) ≤ (a : Int) * b) :
    tri a (3 * a - m) * tri b (3 * b - n) ≤ 4 * crossings D := by
  have M0 : 0 ≤ MM D sb sa := su_nonneg fun _ => su_nonneg fun _ => bi_nonneg _
  have C0 := Int.mul_nonneg (by omega : 0 ≤ 2 * C + 1) (mul_self_nonneg C)
  have C1 := mul_self_nonneg C
  have t := h.total_slack hm2 hn2 hX hY hM hI
  have e := h.edges_low hL hm2 hn2 (by omega) (by omega) hX hY hM hs sa' sb' sa3 sb3
  have c := h.both_cost hL hm2 hn2 ha hb hX hY hI hi hj ei ej
  have u1 : 0 ≤ UB a D sb sa := by
    have z : ∀ F : Fin n → Fin n → Bool, 0 ≤ su fun v => su fun w => bi (LB D sb v w) * bi (F v w) := fun F => su_nonneg fun _ => su_nonneg fun _ => Int.mul_nonneg (bi_nonneg _) (bi_nonneg _)
    have z1 := z (BR a D sb sa)
    have z2 := z (BL a D sb sa)
    have z3 := z (BO a D sb sa)
    unfold UB; omega
  have u2 : 0 ≤ UA b D sb sa := by
    have z : ∀ F : Fin m → Fin m → Bool, 0 ≤ su fun v => su fun w => bi (LA D sa v w) * bi (F v w) := fun F => su_nonneg fun _ => su_nonneg fun _ => Int.mul_nonneg (bi_nonneg _) (bi_nonneg _)
    have z1 := z (AR b D sb sa)
    have z2 := z (AL b D sb sa)
    have z3 := z (AO b D sb sa)
    unfold UA; omega
  have u3 : 0 ≤ Q4 fun v w s t => bi (SR D sb sa v w s t) := su_nonneg fun _ => su_nonneg fun _ => su_nonneg fun _ => su_nonneg fun _ => bi_nonneg _
  have u4 : 0 ≤ Q4 fun v w s t => bi (SL D sb sa v w s t) := su_nonneg fun _ => su_nonneg fun _ => su_nonneg fun _ => su_nonneg fun _ => bi_nonneg _
  unfold KC at k1 k2 k3
  rcases c with c | c | c | c <;> omega

/-- **The lower bound if no two vertices are missing in the same group.** -/
theorem NearAny.none (h : NearAny L a b D sb sa) (hL : 1000 ≤ L) (hm2 : 3 * a ≤ m + 2) (hn2 : 3 * b ≤ n + 2) (ha : 1000 ≤ a) (hb : 1000 ≤ b) (hX : excess (ga sa) a = 0) (hY : excess (gb sb) b = 0)
    {C s g : Int} (hM : MM D sb sa ≤ C) (hI : ∀ q p, IV D sb sa q p = false) (hs : 0 ≤ s) (sa' : 4 * (a : Int) ≤ s * L) (sb' : 4 * (b : Int) ≤ s * L) (sa3 : s + 3 ≤ a) (sb3 : s + 3 ≤ b)
    (ei : ∀ i, i < 3 → -1 ≤ dev (ga sa) a i) (ej : ∀ j, j < 3 → -1 ≤ dev (gb sb) b j) (k : KC C ≤ g) :
    tri a (3 * a - m) * tri b (3 * b - n) ≤ 4 * crossings D + 4 * g := by
  have C0 := Int.mul_nonneg (by have : 0 ≤ MM D sb sa := su_nonneg fun _ => su_nonneg fun _ => bi_nonneg _; omega : 0 ≤ 2 * C + 1) (mul_self_nonneg C)
  have C1 := mul_self_nonneg C
  have t := h.total_few hm2 hn2 hX hY hM hI
  have ei' := fun j (hj : j < 3) => dev_neg hX hj
  have ej' := fun j (hj : j < 3) => dev_neg hY hj
  obtain ⟨μ, μa, μb, μ1⟩ : ∃ μ : Int, μ ≤ a ∧ μ ≤ b ∧ (μ = a ∨ μ = b) := by
    rcases Int.le_total (a : Int) b with r | r
    · exact ⟨a, Int.le_refl _, r, Or.inl rfl⟩
    · exact ⟨b, r, Int.le_refl _, Or.inr rfl⟩
  have v1 := BookCrossing.Stable.edges_low (OL (gb sb) (ga sa) (off D sb sa)) (GL a b D sb sa) (s := 0) fun q p r => by
    have k := corner_one (a := a) (b := b) (h0 := dev (gb sb) b (gb sb q)) (e1 := dev (ga sa) a (pl (gb sb q) 1)) (by omega) (by omega) (ej' _ (pl_lt (gb sb q) 1)) (ej _ (pl_lt (gb sb q) 1)) (ej' _ (gb_lt sb q)) (ei' _ (pl_lt _ _)) (ei _ (pl_lt (gb sb q) 2)) (ei' _ (pl_lt (gb sb q) 2))
    rcases h.GL_ge hL hm2 hn2 (by omega) (by omega) hX hY hs sa' sb' sa3 sb3 μa μb q p r with x | x <;> omega
  have v2 := BookCrossing.Stable.edges_low (OR (gb sb) (ga sa) (off D sb sa)) (GR a b D sb sa) (s := 0) fun q p r => by
    have k := corner_one (a := a) (b := b) (h0 := dev (gb sb) b (gb sb q)) (e1 := dev (ga sa) a (pl (gb sb q) 1)) (by omega) (by omega) (ej' _ (pl_lt (gb sb q) 2)) (ej _ (pl_lt (gb sb q) 2)) (ej' _ (gb_lt sb q)) (ei' _ (pl_lt _ _)) (ei _ (gb_lt sb q)) (ei' _ (gb_lt sb q))
    rcases h.GR_ge hL hm2 hn2 (by omega) (by omega) hX hY hs sa' sb' sa3 sb3 μa μb q p r with x | x <;> omega
  rw [Int.zero_mul] at v1 v2
  unfold KC at k
  omega
end
end BookCrossing.Stable
