import BookCrossing.Wide.Log
import BookCrossing.Wide.Edges
/-!
# Drawings with `n` larger than a constant times `m`

For large `n / m` (`Reg`) we collect what we know about a best drawing (`Drw`); `n` can be arbitrarily large, and there can be pairs of vertices in the wrong order. The surplus is at most `9 b R`, where `R` is a bound for the number of wrong edges between opposite groups (`Drw.surplus_le`).
A wrong edge between opposite groups has at least the value `b / 2`, except at the two corners next to the smaller group of the first part.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

/-- `10 ^ 24` -/
local notation "𝓔" => (1000000000000000000000000 : Int)

/-- the range for `a` and `b`; `R` is a bound for the number of wrong edges between opposite groups -/
structure Reg (R : Int) (L a b : Nat) : Prop where
  hR : 1 ≤ R
  r1 : ∃ S : Nat, 1 ≤ S ∧ R ≤ (2 ^ S : Nat) ∧ 𝓔 * (R * S) ≤ b
  r2 : 𝓔 ≤ a
  r4 : 𝓔 ≤ L
  r5 : (b : Int) ≤ a * R

/-- what we know about a best drawing in this range -/
structure Drw {m n : Nat} (R : Int) (L a b : Nat) (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) : Prop where
  near : Close L a b D sb sa
  reg : Reg R L a b
  hX : excess (ga sa) a = 0
  hY : 1000000 * ((a : Int) * excess (gb sb) b) ≤ b
  hD : ∀ j, j < 3 → 0 ≤ b + 100000 * ((a : Int) * (dev (gb sb) b j + 1))
  hM : MM D sb sa ≤ R
  hm : m + 2 = 3 * a
  hn : n ≤ 3 * b
  hn2 : 3 * b ≤ n + 2
  hc : 4 * (crossings D : Int) ≤ tri a (3 * a - m) * tri b (3 * b - n)

/-! ## Numbers -/
/-- what an edge costs more if its end in the first part is not the last vertex of its group -/
theorem rest_ge {a b l l' h2 e0 X Y s s' H : Int} (ha : 1000 ≤ a) (hb : 1000 ≤ b) (hl : 0 ≤ l) (hl' : 0 ≤ l') (s1 : l + 1 ≤ b + H) (s2 : l' + 1 ≤ a) (e0' : -2 ≤ e0) (h2' : -H ≤ h2) (hH : 1000 * H ≤ b)
    (hX : 2 * X ≤ s * l) (hY : 2 * Y ≤ s' * l') (sa : 1000 * s ≤ a) (sb : 1000 * s' ≤ b) :
    17 * (b * l') ≤ 10 * (l * (2 * a + e0 - 1) + l' * (2 * b + h2 - 1) - 2 * (l * l') - 2 * X - 2 * Y) := by
  have p1 := Int.mul_nonneg hl (by omega : 0 ≤ a - 1 - l')
  have p2 := Int.mul_nonneg hl' (by omega : 0 ≤ b + H - 1 - l)
  have p3 := Int.mul_nonneg hl (by omega : 0 ≤ a - 1000 * s)
  have p4 := Int.mul_nonneg hl' (by omega : 0 ≤ b - 1000 * s')
  have p5 := Int.mul_nonneg hl' (by omega : 0 ≤ b - 1000 * H)
  have p6 := Int.mul_nonneg hl (by omega : 0 ≤ e0 + 2)
  have p7 := Int.mul_nonneg hl' (by omega : 0 ≤ h2 + H)
  have p8 := Int.mul_nonneg hl (by omega : 0 ≤ a - 1000)
  have p9 := Int.mul_nonneg hl' (by omega : 0 ≤ b - 1000)
  grind
/-- the value of an edge -/
theorem few_wide {a b l r l' r' h0 h1 h2 e0 e1 e2 X Y s s' H : Int} (ha : 1000 ≤ a) (hb : 1000 ≤ b) (hl : 0 ≤ l) (hl' : 0 ≤ l') (hr' : 0 ≤ r') (hr : 0 ≤ r) (s1 : l + r + 1 = b + h0) (s2 : l' + r' + 1 = a + e1)
    (e0' : -2 ≤ e0) (e1' : -2 ≤ e1 ∧ e1 ≤ 0) (e2' : -2 ≤ e2 ∧ e2 ≤ 0) (h0' : -H ≤ h0 ∧ h0 ≤ H) (h1' : -H ≤ h1 ∧ h1 ≤ H) (h2' : -H ≤ h2) (hH : 100000 * H ≤ b) (hD : 0 ≤ b + 100000 * (a * (h1 + 1)))
    (hX : 2 * X ≤ s * l) (hY : 2 * Y ≤ s' * l') (sa : 1000 * s ≤ a) (sb : 1000 * s' ≤ b) :
    100 * (b * (e2 + 1)) + 170 * (b * l') ≤ 100 * few a b l r l' r' h0 h1 h2 e0 e1 e2 X Y + b := by
  have H0 : 0 ≤ H := by omega
  have k := rest_ge (h2 := h2) (e0 := e0) ha hb hl hl' (by omega : l + 1 ≤ b + H) (by omega) e0' h2' (by omega) hX hY sa sb
  have p2 := Int.mul_nonneg (by omega : 0 ≤ -e2) (by omega : 0 ≤ H - h1)
  have p3 := Int.mul_nonneg (by omega : 0 ≤ 1 - e1) (by omega : 0 ≤ H - h0)
  have p4 := Int.mul_nonneg H0 (by omega : 0 ≤ e2 + 2)
  have p5 := Int.mul_nonneg H0 (by omega : 0 ≤ e1 + 2)
  have c : 100 * (b * (e2 + 1)) ≤ 100 * corner a b h0 h1 e1 e2 + b := by
    have q2 : h1 * e2 = -e2 * (H - h1) - 2 * H + H * (e2 + 2) := by grind
    have q3 : (e1 - 1) * h0 = (1 - e1) * (H - h0) - 3 * H + H * (e1 + 2) := by grind
    unfold corner
    rw [q2, q3]
    omega
  rw [few_eq s1 s2]
  omega
/-- the influence of the wrong edges to neighbouring groups -/
theorem influence' {L a : Nat} (hL : 𝓔 ≤ L) (ha : 𝓔 ≤ a) : ∃ s : Int, 4 * (a : Int) ≤ s * L ∧ 1000000000 * s ≤ a := by
  have L0 : 0 < (L : Int) := by omega
  refine ⟨4 * (a : Int) / L + 1, ?_, ?_⟩
  · have k1 := Int.mul_ediv_add_emod (4 * (a : Int)) L
    have k2 := Int.emod_lt_of_pos (4 * (a : Int)) L0
    have k3 : (4 * (a : Int) / L + 1) * L = L * (4 * (a : Int) / L) + L := by grind
    omega
  · have k0 := Int.ediv_nonneg (by omega : 0 ≤ 4 * (a : Int)) (by omega : 0 ≤ (L : Int))
    have k1 : 4 * (a : Int) / L * L ≤ 4 * a := Int.ediv_mul_le _ (by omega)
    have k2 := Int.mul_le_mul_of_nonneg_left hL k0
    omega

section
variable {m n L a b : Nat} {R : Int} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat}
theorem Reg.few (z : Reg R L a b) : 𝓔 * R ≤ b := by
  obtain ⟨S, h1, _, h3⟩ := z.r1
  have := Int.mul_le_mul_of_nonneg_left (by omega : (1 : Int) ≤ S) (by have := z.hR; omega : 0 ≤ R)
  omega
theorem Reg.sizes (z : Reg R L a b) : 𝓔 ≤ a ∧ 𝓔 ≤ b := by
  have := z.r2; have := z.hR; have := z.few; omega
/-- the sizes of the groups of the second part -/
theorem Drw.dev_b (h : Drw R L a b D sb sa) : ∃ H : Int, 0 ≤ H ∧ 100000000000000000000 * H ≤ b ∧ 10000000000 * (H * H) ≤ b * R ∧ (excess (gb sb) b + 2) ≤ H ∧ ∀ j, j < 3 → -H ≤ dev (gb sb) b j ∧ dev (gb sb) b j ≤ H := by
  have z := h.reg.sizes
  have y0 := excess_nonneg (gb sb) b
  have hY := h.hY
  have r5 := h.reg.r5
  have hR := h.reg.hR
  have e0 : 𝓔 * excess (gb sb) b ≤ a * excess (gb sb) b := Int.mul_le_mul_of_nonneg_right z.1 y0
  refine ⟨excess (gb sb) b + 2, by omega, by omega, ?_, Int.le_refl _, fun j hj => ?_⟩
  · -- the square
    have p := Int.mul_le_mul hY hY (by omega) (by omega)
    have q := Int.mul_le_mul_of_nonneg_left r5 (by omega : 0 ≤ (b : Int))
    have bR := Int.mul_le_mul_of_nonneg_left hR (by omega : 0 ≤ (b : Int))
    generalize excess (gb sb) b = y at *
    have k : 1000000000000 * (y * y) ≤ b * R := by
      refine Int.le_of_mul_le_mul_left (a := (a : Int)) ?_ (by omega)
      have w := Int.mul_le_mul_of_nonneg_right (by omega : 1 ≤ (a : Int)) (Int.mul_nonneg (by omega : 0 ≤ (a : Int)) (mul_self_nonneg y))
      have e2 : 1000000 * ((a : Int) * y) * (1000000 * (a * y)) = 1000000000000 * (a * (a * (y * y))) := by grind
      have e3 : (a : Int) * (1000000000000 * (y * y)) = 1000000000000 * (a * (y * y)) := by grind
      have e4 : (b : Int) * (a * R) = a * (b * R) := by grind
      omega
    have sq := mul_self_nonneg (y - 2)
    have e5 : (y - 2) * (y - 2) = y * y - 4 * y + 4 := by grind
    have e6 : (y + 2) * (y + 2) = y * y + 4 * y + 4 := by grind
    rw [e6]; omega
  · have := dev_le (gb_lt sb) h.hn hj
    have := h.hn2
    omega
theorem Drw.dev_a (h : Drw R L a b D sb sa) {i : Nat} (hi : i < 3) : -2 ≤ dev (ga sa) a i ∧ dev (ga sa) a i ≤ 0 :=
  ⟨dev_two h.near.ga_lt h.hX (by have := h.hm; omega) hi, dev_neg h.hX hi⟩
/-- the value of a wrong edge with `f = 2` -/
theorem Drw.GL_wide (h : Drw R L a b D sb sa) {q : Fin n} {p : Fin m} (r : OL (gb sb) (ga sa) (off D sb sa) q p = true) :
    100 * (b * (dev (ga sa) a (pl (gb sb q) 2) + 1)) + 170 * (b * lf (LA D sa) p) ≤ 100 * GL a b D sb sa q p + b := by
  have z := h.reg.sizes
  have r4 := h.reg.r4
  have jq := gb_lt sb q
  have s1 := (ord_b (D := D) h.near.rb).size q
  have s2 := (ord_a (D := D) h.near.ra).size p
  have ip : ga sa p = pl (gb sb q) 1 := ol_iff r
  obtain ⟨H, H0, H1, _, _, H2⟩ := h.dev_b
  obtain ⟨s, t1, t2⟩ := influence' r4 z.1
  obtain ⟨s', t1', t2'⟩ := influence' r4 z.2
  rw [GL_eq ip]
  exact few_wide (H := H) (s := s) (s' := s') (by omega) (by omega) (lf_nonneg q) (lf_nonneg p) (rg_nonneg p) (rg_nonneg q) (by unfold dev; omega) (by rw [← ip]; unfold dev; omega) (h.dev_a jq).1 (h.dev_a (pl_lt _ _)) (h.dev_a (pl_lt _ _))
    (H2 _ jq) (H2 _ (pl_lt _ _)) (H2 _ (pl_lt _ _)).1 (by omega) (h.hD _ (pl_lt _ _)) (before_small (by omega) (lf_nonneg q) (h.near.xr_before (by omega) (by omega) q).2 t1) (before_small (by omega) (lf_nonneg p) (h.near.yr_before (by omega) (by omega) p).2 t1') (by omega) (by omega)
/-- the value of a wrong edge with `f = 1` -/
theorem Drw.GR_wide (h : Drw R L a b D sb sa) {q : Fin n} {p : Fin m} (r : OR (gb sb) (ga sa) (off D sb sa) q p = true) :
    100 * (b * (dev (ga sa) a (gb sb q) + 1)) + 170 * (b * rg (LA D sa) p) ≤ 100 * GR a b D sb sa q p + b := by
  have z := h.reg.sizes
  have r4 := h.reg.r4
  have jq := gb_lt sb q
  have s1 := (ord_b (D := D) h.near.rb).size q
  have s2 := (ord_a (D := D) h.near.ra).size p
  have ip : ga sa p = pl (gb sb q) 1 := or_iff r
  obtain ⟨H, H0, H1, _, _, H2⟩ := h.dev_b
  obtain ⟨s, t1, t2⟩ := influence' r4 z.1
  obtain ⟨s', t1', t2'⟩ := influence' r4 z.2
  rw [GR_eq ip]
  exact few_wide (H := H) (s := s) (s' := s') (by omega) (by omega) (rg_nonneg q) (rg_nonneg p) (lf_nonneg p) (lf_nonneg q) (by unfold dev; omega) (by rw [← ip]; unfold dev; omega) (h.dev_a (pl_lt _ _)).1 (h.dev_a (pl_lt _ _)) (h.dev_a jq)
    (H2 _ jq) (H2 _ (pl_lt _ _)) (H2 _ (pl_lt _ _)).1 (by omega) (h.hD _ (pl_lt _ _)) (before_small (by omega) (rg_nonneg q) (h.near.xl_before (by omega) (by omega) q).2 t1) (before_small (by omega) (rg_nonneg p) (h.near.yl_before (by omega) (by omega) p).2 t1') (by omega) (by omega)

/-- the correction because of the sizes of the groups -/
theorem Drw.corr (h : Drw R L a b D sb sa) : 1000000 * ((sqd (ga sa) a - (3 * a - m)) * (sqd (gb sb) b - (3 * b - n))) ≤ b * R := by
  have k := h.near.sq_wide (by have := h.hm; omega) h.hn h.hn2 h.hX
  obtain ⟨H, H0, _, H1, H2, _⟩ := h.dev_b
  have y := excess_nonneg (gb sb) b
  have := Int.mul_le_mul H2 H2 (by omega) H0
  have := mul_self_nonneg H
  omega
/-- the numbers for `Drw.surplus_le` -/
theorem surplus_num {R b S c U X G cr v s : Int} (hR : 1 ≤ R) (hs : 1 ≤ s) (r1 : 𝓔 * (R * s) ≤ b) {W : Int} (k : 2 * U + 8 * G + S + 8 * W ≤ 8 * c + 8 * X + 2 * cr + 4800 * (R * R * s)) (hc : 4 * c ≤ U) (hX : X ≤ R * R) (hcr : 1000000 * cr ≤ b * R)
    (hG : v * (b * R) ≤ 100 * G) : 100 * S + 800 * W ≤ (1 - 8 * v) * (b * R) := by
  have RR := mul_self_nonneg R
  have Rs := Int.mul_nonneg (by omega : 0 ≤ R) (by omega : 0 ≤ s)
  have b0 : 0 ≤ b := by omega
  have p1 := Int.mul_le_mul_of_nonneg_left r1 (by omega : 0 ≤ R)
  have p2 := Int.mul_le_mul_of_nonneg_right hR b0
  have p3 := Int.mul_le_mul_of_nonneg_left hs RR
  have e1 : R * (𝓔 * (R * s)) = 𝓔 * (R * R * s) := by grind
  have e2 : R * b = b * R := Int.mul_comm _ _
  have e3 : (1 - 8 * v) * (b * R) = b * R - 8 * (v * (b * R)) := by grind
  rw [e3]
  omega
/-- **The surplus is not too large**, and there are not too many pairs in the wrong order. -/
theorem Drw.surplus_swaps (h : Drw R L a b D sb sa) : surplus D sb sa a b + 8 * (su fun q => su fun p => bi (IV D sb sa q p) * TV (IV D sb sa) (gb sb) (ga sa) (off D sb sa) q p) ≤ 9 * (b * R) := by
  have z := h.reg.sizes
  have hR := h.reg.hR
  obtain ⟨s, s1, s2, s3⟩ := h.reg.r1
  have k := h.near.half h.hM s1 s2
  have dx := dx_le (D := D) (sb := sb) (sa := sa)
  have cM := ct_types (D := D) (sb := sb) (sa := sa)
  have cL := ct_nonneg (OL (gb sb) (ga sa) (off D sb sa))
  have cR := ct_nonneg (OR (gb sb) (ga sa) (off D sb sa))
  have hM := h.hM
  have dx' := Int.mul_le_mul hM hM (by omega) (by omega)
  have low : ∀ (e x v : Int), -2 ≤ e → 0 ≤ x → 100 * (b * (e + 1)) + 170 * (b * x) ≤ 100 * v + b → -(101 * (b : Int)) ≤ 100 * v := fun e x v h1 h2 h3 => by
    have p1 := Int.mul_nonneg (by omega : 0 ≤ (b : Int)) (by omega : 0 ≤ e + 2)
    have p2 := Int.mul_nonneg (by omega : 0 ≤ (b : Int)) h2
    have e1 : (b : Int) * (e + 2) = b * (e + 1) + b := by grind
    omega
  have v1 := edges_ge (OL (gb sb) (ga sa) (off D sb sa)) (fun q p => 100 * GL a b D sb sa q p) (v := -(101 * (b : Int))) fun q p r => low _ _ _ (h.dev_a (pl_lt _ _)).1 (lf_nonneg _) (h.GL_wide r)
  have v2 := edges_ge (OR (gb sb) (ga sa) (off D sb sa)) (fun q p => 100 * GR a b D sb sa q p) (v := -(101 * (b : Int))) fun q p r => low _ _ _ (h.dev_a (gb_lt _ _)).1 (rg_nonneg _) (h.GR_wide r)
  have pull : ∀ (O : Fin n → Fin m → Bool) (V : Fin n → Fin m → Int), (su fun q => su fun p => bi (O q p) * (100 * V q p)) = 100 * su fun q => su fun p => bi (O q p) * V q p := fun O V => by
    rw [← su_smul]; refine su_congr fun q => ?_
    rw [← su_smul]; exact su_congr fun p => Int.mul_left_comm _ _ _
  rw [pull] at v1 v2
  have u := Int.mul_le_mul_of_nonneg_left (by omega : ct (OL (gb sb) (ga sa) (off D sb sa)) + ct (OR (gb sb) (ga sa) (off D sb sa)) ≤ R) (by omega : 0 ≤ (b : Int))
  rw [Int.mul_add] at u
  have fin := surplus_num (b := b) (v := -101) (s := s) (W := su fun q => su fun p => bi (IV D sb sa q p) * TV (IV D sb sa) (gb sb) (ga sa) (off D sb sa) q p) (S := surplus D sb sa a b) (c := crossings D) (U := tri a (3 * a - m) * tri b (3 * b - n)) (X := Q4 (fun v w s t => bi (DX D sb sa v s w t)))
    (cr := (sqd (ga sa) a - (3 * a - m)) * (sqd (gb sb) b - (3 * b - n))) (G := (su fun q => su fun p => bi (OL (gb sb) (ga sa) (off D sb sa) q p) * GL a b D sb sa q p) + su fun q => su fun p => bi (OR (gb sb) (ga sa) (off D sb sa) q p) * GR a b D sb sa q p)
    hR (by omega) s3 (by omega) h.hc (by omega) h.corr (by
      have e1 : -(101 * (b : Int)) * ct (OL (gb sb) (ga sa) (off D sb sa)) = -(101 * (b * ct (OL (gb sb) (ga sa) (off D sb sa)))) := by grind
      have e2 : -(101 * (b : Int)) * ct (OR (gb sb) (ga sa) (off D sb sa)) = -(101 * (b * ct (OR (gb sb) (ga sa) (off D sb sa)))) := by grind
      rw [e1] at v1; rw [e2] at v2; omega)
  have := Int.mul_nonneg (by omega : 0 ≤ (b : Int)) (by omega : 0 ≤ R)
  omega

/-- the pairs in the wrong order cost something -/
theorem Close.swaps_nonneg (h : Close L a b D sb sa) (hL : 1000 ≤ L) (hm : m ≤ 3 * a) (hn : n ≤ 3 * b) (ha : 100 ≤ a) (hb : 100 ≤ b) :
    a * b * (su fun q => su fun p => bi (IV D sb sa q p)) ≤ 2 * su fun q => su fun p => bi (IV D sb sa q p) * TV (IV D sb sa) (gb sb) (ga sa) (off D sb sa) q p := by
  rw [← su_smul, ← su_smul]
  refine su_le fun q => ?_
  rw [← su_smul, ← su_smul]
  refine su_le fun p => ?_
  have e : (a : Int) * b * bi (IV D sb sa q p) = bi (IV D sb sa q p) * (a * b) := Int.mul_comm _ _
  have e2 : 2 * (bi (IV D sb sa q p) * TV (IV D sb sa) (gb sb) (ga sa) (off D sb sa) q p) = bi (IV D sb sa q p) * (2 * TV (IV D sb sa) (gb sb) (ga sa) (off D sb sa) q p) := Int.mul_left_comm _ _ _
  rw [e, e2]
  exact bi_mul_le fun r => h.swap hm hn hL ha hb q p r
theorem Drw.swaps (h : Drw R L a b D sb sa) : a * b * (su fun q => su fun p => bi (IV D sb sa q p)) ≤ 2 * su fun q => su fun p => bi (IV D sb sa q p) * TV (IV D sb sa) (gb sb) (ga sa) (off D sb sa) q p := by
  have z := h.reg.sizes
  have r4 := h.reg.r4
  have := h.hm
  exact h.near.swaps_nonneg (by omega) (by omega) h.hn (by omega) (by omega)
theorem Drw.surplus_le (h : Drw R L a b D sb sa) : surplus D sb sa a b ≤ 9 * (b * R) := by
  have k := h.surplus_swaps
  have k1 := h.swaps
  have k2 : 0 ≤ (a : Int) * b * (su fun q => su fun p => bi (IV D sb sa q p)) := Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)) (su_nonneg fun _ => su_nonneg fun _ => bi_nonneg _)
  omega

/-- the numbers for the loss of a single edge -/
theorem edge_num {R b S G E s : Int} (hR : 1 ≤ R) (r1 : 𝓔 * (R * s) ≤ b) (hs : 1 ≤ s) (hS : S ≤ 9 * (b * R)) (k : 16 * (1000000 * R * G) ≤ 16 * (1000000 * R * E) + S + 4800 * (1000000 * R * (1000000 * R) * (s + 20))) : 1000000 * G ≤ 1000000 * E + b := by
  refine Int.le_of_mul_le_mul_left (a := R) ?_ (by omega)
  have p1 := Int.mul_le_mul_of_nonneg_left r1 (by omega : 0 ≤ R)
  have Rs := Int.mul_nonneg (by omega : 0 ≤ R) (by omega : 0 ≤ s)
  have e1 : R * (𝓔 * (R * s)) = 𝓔 * (R * R * s) := by grind
  have e2 : 1000000 * R * (1000000 * R) * (s + 20) ≤ 21000000000000 * (R * R * s) := by
    have RR := mul_self_nonneg R
    have := Int.mul_le_mul_of_nonneg_left (by omega : s + 20 ≤ 21 * s) (by omega : 0 ≤ 1000000000000 * (R * R))
    grind
  have e3 : 1000000 * R * G = 1000000 * (R * G) := Int.mul_assoc _ _ _
  have e4 : 1000000 * R * E = 1000000 * (R * E) := Int.mul_assoc _ _ _
  have e5 : R * (1000000 * G) = 1000000 * (R * G) := Int.mul_left_comm _ _ _
  have e6 : R * (1000000 * E + b) = 1000000 * (R * E) + b * R := by grind
  have e7 : R * b = b * R := Int.mul_comm _ _
  have e8 := Int.mul_nonneg (by omega : 0 ≤ b) (by omega : 0 ≤ R)
  rw [e3, e4] at k
  rw [e5, e6]
  omega
/-- **The loss of a single edge is small.** -/
theorem Drw.EL_low (h : Drw R L a b D sb sa) (q : Fin n) (p : Fin m) : 1000000 * GL a b D sb sa q p ≤ 1000000 * EL D sb sa q p + b := by
  have hR := h.reg.hR
  obtain ⟨s, s1, s2, s3⟩ := h.reg.r1
  have P : 2 ^ (s + 20) = 1048576 * 2 ^ s := by rw [Nat.pow_add, Nat.mul_comm]
  exact edge_num (s := s) hR s3 (by omega) h.surplus_le (h.near.EL_ge q p (K := 1000000 * R) (S := s + 20) (by omega) (by omega) (by omega))
end
end BookCrossing.Stable
