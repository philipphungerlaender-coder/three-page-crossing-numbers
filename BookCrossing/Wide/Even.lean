import BookCrossing.Wide.Value
/-!
# No two vertices are missing in one group of the first part

Then no wrong edge between opposite groups saves more than a small part of `b` (`Drw.G_even`). All together they save at most `b² / (8 a)` (`Drw.even_low`).
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

/-- `10 ^ 24` -/
local notation "𝓔" => (1000000000000000000000000 : Int)

/-- the value of an edge -/
theorem few_even {a b l r l' r' h0 h1 h2 e0 e1 e2 X Y s s' H : Int} (ha : 1000 ≤ a) (hb : 1000000 ≤ b) (hl : 0 ≤ l) (hl' : 0 ≤ l') (hr' : 0 ≤ r') (hr : 0 ≤ r) (s1 : l + r + 1 = b + h0) (s2 : l' + r' + 1 = a + e1)
    (e0' : -2 ≤ e0) (e1' : -2 ≤ e1 ∧ e1 ≤ 0) (e2' : -1 ≤ e2 ∧ e2 ≤ 0) (h0' : -H ≤ h0 ∧ h0 ≤ H) (h1' : -H ≤ h1 ∧ h1 ≤ H) (h2' : -H ≤ h2) (hH : 100000000 * H ≤ b) (hD : 0 ≤ b + 100000 * (a * (h1 + 1)))
    (hX : 2 * X ≤ s * l) (hY : 2 * Y ≤ s' * l') (sa : 1000 * s ≤ a) (sb : 1000 * s' ≤ b) :
    0 ≤ b + 50000 * few a b l r l' r' h0 h1 h2 e0 e1 e2 X Y := by
  have H0 : 0 ≤ H := by omega
  have k := rest_ge (h2 := h2) (e0 := e0) ha (by omega : 1000 ≤ b) hl hl' (by omega : l + 1 ≤ b + H) (by omega) e0' h2' (by omega) hX hY sa sb
  have p2 := Int.mul_nonneg (by omega : 0 ≤ -e2) (by omega : 0 ≤ H - h1)
  have p3 := Int.mul_nonneg (by omega : 0 ≤ 1 - e1) (by omega : 0 ≤ H - h0)
  have p4 := Int.mul_nonneg H0 (by omega : 0 ≤ e2 + 2)
  have p5 := Int.mul_nonneg H0 (by omega : 0 ≤ e1 + 2)
  have p6 := Int.mul_nonneg (by omega : 0 ≤ b) (by omega : 0 ≤ e2 + 1)
  have p7 := Int.mul_nonneg (by omega : 0 ≤ b) hl'
  have c : 0 ≤ b + 50000 * corner a b h0 h1 e1 e2 := by
    have q2 : h1 * e2 = -e2 * (H - h1) - 2 * H + H * (e2 + 2) := by grind
    have q3 : (e1 - 1) * h0 = (1 - e1) * (H - h0) - 3 * H + H * (e1 + 2) := by grind
    unfold corner
    rw [q2, q3]
    omega
  rw [few_eq s1 s2]
  omega

section
variable {m n L a b : Nat} {R : Int} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat}
/-- the values of the wrong edges -/
theorem Drw.G_even (h : Drw R L a b D sb sa) (ei : ∀ i, i < 3 → -1 ≤ dev (ga sa) a i) : (∀ q p, OL (gb sb) (ga sa) (off D sb sa) q p = true → 0 ≤ b + 50000 * GL a b D sb sa q p) ∧
    ∀ q p, OR (gb sb) (ga sa) (off D sb sa) q p = true → 0 ≤ b + 50000 * GR a b D sb sa q p := by
  have z := h.reg.sizes
  have r4 := h.reg.r4
  obtain ⟨H, H0, H1, _, _, H2⟩ := h.dev_b
  obtain ⟨s, t1, t2⟩ := influence' r4 z.1
  obtain ⟨s', t1', t2'⟩ := influence' r4 z.2
  refine ⟨fun q p r => ?_, fun q p r => ?_⟩
  · have jq := gb_lt sb q
    have s1 := (ord_b (D := D) h.near.rb).size q
    have s2 := (ord_a (D := D) h.near.ra).size p
    have ip : ga sa p = pl (gb sb q) 1 := ol_iff r
    rw [GL_eq ip]
    exact few_even (H := H) (s := s) (s' := s') (by omega) (by omega) (lf_nonneg q) (lf_nonneg p) (rg_nonneg p) (rg_nonneg q) (by unfold dev; omega) (by rw [← ip]; unfold dev; omega) (h.dev_a jq).1 (h.dev_a (pl_lt _ _)) ⟨ei _ (pl_lt _ _), (h.dev_a (pl_lt _ _)).2⟩
      (H2 _ jq) (H2 _ (pl_lt _ _)) (H2 _ (pl_lt _ _)).1 (by omega) (h.hD _ (pl_lt _ _)) (before_small (by omega) (lf_nonneg q) (h.near.xr_before (by omega) (by omega) q).2 t1) (before_small (by omega) (lf_nonneg p) (h.near.yr_before (by omega) (by omega) p).2 t1') (by omega) (by omega)
  · have jq := gb_lt sb q
    have s1 := (ord_b (D := D) h.near.rb).size q
    have s2 := (ord_a (D := D) h.near.ra).size p
    have ip : ga sa p = pl (gb sb q) 1 := or_iff r
    rw [GR_eq ip]
    exact few_even (H := H) (s := s) (s' := s') (by omega) (by omega) (rg_nonneg q) (rg_nonneg p) (lf_nonneg p) (lf_nonneg q) (by unfold dev; omega) (by rw [← ip]; unfold dev; omega) (h.dev_a (pl_lt _ _)).1 (h.dev_a (pl_lt _ _)) ⟨ei _ jq, (h.dev_a jq).2⟩
      (H2 _ jq) (H2 _ (pl_lt _ _)) (H2 _ (pl_lt _ _)).1 (by omega) (h.hD _ (pl_lt _ _)) (before_small (by omega) (rg_nonneg q) (h.near.xl_before (by omega) (by omega) q).2 t1) (before_small (by omega) (rg_nonneg p) (h.near.yl_before (by omega) (by omega) p).2 t1') (by omega) (by omega)
end
/-- the numbers for `Drw.even_low` -/
theorem even_num {a b R S P T C M cL cR : Int} (hR : 1 ≤ R) (hS : 1 ≤ S) (r1 : 𝓔 * (R * S) ≤ b) (r2 : 1 ≤ a) (P0 : 0 ≤ P) (P1 : 50000 * P ≤ b) (aR : a * R ≤ 6000 * b) (hM : cL + cR ≤ R) (M0 : 0 ≤ M) (MR : M ≤ R)
    (h : 2 * T + 8 * (-P * cL) + 8 * (-P * cR) ≤ 8 * C + 8 * (M * M) + 4800 * (R * R * S)) : a * (2 * T) ≤ a * (8 * C) + b * b := by
  have b0 : 0 ≤ b := by
    have := Int.mul_nonneg (by omega : 0 ≤ R) (by omega : 0 ≤ S)
    omega
  have q1 := Int.mul_le_mul_of_nonneg_left hM P0
  rw [Int.mul_add] at q1
  rw [Int.neg_mul, Int.neg_mul] at h
  have q2 := Int.mul_le_mul MR MR M0 (by omega)
  have q3 := Int.mul_le_mul aR P1 (Int.mul_nonneg (by decide) P0) (by omega)
  have RS0 := Int.mul_nonneg (by omega : 0 ≤ R) (by omega : 0 ≤ S)
  have RS1 : R ≤ R * S := by have := Int.mul_le_mul_of_nonneg_left hS (by omega : 0 ≤ R); omega
  have q4 := Int.mul_le_mul_of_nonneg_right aR RS0
  have q5 := Int.mul_le_mul_of_nonneg_left r1 b0
  have q6 := Int.mul_le_mul_of_nonneg_right aR (by omega : 0 ≤ R)
  have q7 := Int.mul_le_mul_of_nonneg_left (by omega : 𝓔 * R ≤ b) b0
  have bb := mul_self_nonneg b
  have q9 := Int.mul_le_mul_of_nonneg_left (by omega : 2 * T ≤ 8 * C + 8 * (P * R) + 8 * (R * R) + 4800 * (R * R * S)) (by omega : 0 ≤ a)
  have e1 : a * R * (50000 * P) = 50000 * (a * (P * R)) := by grind
  have e2 : 6000 * b * b = 6000 * (b * b) := Int.mul_assoc _ _ _
  have e3 : a * R * (R * S) = a * (R * R * S) := by grind
  have e4 : 6000 * b * (R * S) = 6000 * (b * (R * S)) := Int.mul_assoc _ _ _
  have e5 : b * (𝓔 * (R * S)) = 𝓔 * (b * (R * S)) := Int.mul_left_comm _ _ _
  have e6 : a * R * R = a * (R * R) := Int.mul_assoc _ _ _
  have e7 : 6000 * b * R = 6000 * (b * R) := Int.mul_assoc _ _ _
  have e8 : b * (𝓔 * R) = 𝓔 * (b * R) := Int.mul_left_comm _ _ _
  have e10 : a * (8 * C + 8 * (P * R) + 8 * (R * R) + 4800 * (R * R * S)) = a * (8 * C) + 8 * (a * (P * R)) + 8 * (a * (R * R)) + 4800 * (a * (R * R * S)) := by grind
  rw [e1, e2] at q3
  rw [e3, e4] at q4
  rw [e5] at q5
  rw [e6, e7] at q6
  rw [e8] at q7
  rw [e10] at q9
  omega
section
variable {m n L a b : Nat} {R : Int} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat}
/-- **No two vertices are missing in one group of the first part.** Then the wrong edges save at most `b² / (8 a)`. -/
theorem Drw.even_low (h : Drw R L a b D sb sa) (ei : ∀ i, i < 3 → -1 ≤ dev (ga sa) a i) (aR : a * R ≤ 6000 * b) : a * (2 * (tri a (3 * a - m) * tri b (3 * b - n))) ≤ a * (8 * crossings D) + b * b := by
  have z := h.reg.sizes
  have hm := h.hm
  obtain ⟨g1, g2⟩ := h.G_even ei
  obtain ⟨S, S1, S2, S3⟩ := h.reg.r1
  have k := h.near.half h.hM S1 S2
  have sw := h.swaps
  have sw0 : 0 ≤ (a : Int) * b * (su fun q => su fun p => bi (IV D sb sa q p)) := Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)) (su_nonneg fun _ => su_nonneg fun _ => bi_nonneg _)
  have dx := dx_le (D := D) (sb := sb) (sa := sa)
  have cM := ct_types (D := D) (sb := sb) (sa := sa)
  have v1 := edges_ge (OL (gb sb) (ga sa) (off D sb sa)) (GL a b D sb sa) (v := -((b : Int) / 50000)) fun q p r => by have := g1 q p r; omega
  have v2 := edges_ge (OR (gb sb) (ga sa) (off D sb sa)) (GR a b D sb sa) (v := -((b : Int) / 50000)) fun q p r => by have := g2 q p r; omega
  have sp := surplus_nonneg (D := D) (sb := sb) (sa := sa) (a := a) (b := b)
  have M0 : 0 ≤ MM D sb sa := su_nonneg fun _ => su_nonneg fun _ => bi_nonneg _
  have hM := h.hM
  -- there is no correction term
  have cr : sqd (ga sa) a - (3 * a - m) = 0 := by
    have s := dev_sum h.near.ga_lt a
    have sq : ∀ i, i < 3 → dev (ga sa) a i * dev (ga sa) a i = -dev (ga sa) a i := fun i hi => by
      have := ei i hi
      have := (h.dev_a hi).2
      rcases (by omega : dev (ga sa) a i = 0 ∨ dev (ga sa) a i = -1) with f | f <;> rw [f] <;> rfl
    unfold sqd
    rw [sq 0 (by decide), sq 1 (by decide), sq 2 (by decide)]; omega
  rw [cr, Int.zero_mul] at k
  exact even_num (R := R) (S := S) (P := (b : Int) / 50000) h.reg.hR (by omega) S3 (by omega) (by omega) (by omega) aR (cL := ct (OL (gb sb) (ga sa) (off D sb sa))) (cR := ct (OR (gb sb) (ga sa) (off D sb sa))) (by omega) M0 hM (by omega)
end
end BookCrossing.Stable
