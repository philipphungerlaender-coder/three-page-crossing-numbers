import BookCrossing.Lower.Extra
/-!
# The lower bound in the main case

`Main.lower`: a drawing in the main case with `k` and `l` wrong edges at the two corners has at least `U - w m n k l` crossings, up to the order of `k` and `l`.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag BookCrossing.Ratio

/-! ## Numbers -/
/-- what `N` cells save at a corner with `k` wrong edges -/
theorem bonus_ge {θ : Int} {e k : Nat} (he : (e : Int) = θ) (hθ : θ = 0 ∨ θ = 1) {N : Int} : 4 * ((k : Int) * N) ≤ 2 * ((1 + θ) * (N * (N + 1))) + 4 * (bonus e k : Nat) := by
  rcases k with _ | j
  · have h1 := mul_succ_nonneg N
    rcases hθ with rfl | rfl <;> omega
  · rcases hθ with rfl | rfl
    · have e0 : e = 0 := by omega
      subst e0
      have h1 : 2 * bonus 0 (j + 1) = (j + 1) * j := by
        show 2 * ((j + 1) * (j + 1 - 1) / 2) = _
        rw [Nat.add_sub_cancel]
        have : (j + 1) * j % 2 = 0 := by
          rcases Nat.mod_two_eq_zero_or_one j with g | g
          · rw [Nat.mul_mod, g, Nat.mul_zero]
          · rw [Nat.mul_mod, Nat.add_mod, g]
        omega
      have h2 : 2 * (bonus 0 (j + 1) : Int) = (j + 1) * j := by exact_mod_cast h1
      have h3 := mul_succ_nonneg (N - (j + 1 : Int))
      push_cast
      grind
    · have e0 : e = 1 := by omega
      subst e0
      have h1 : bonus 1 (j + 1) = j * j / 4 := rfl
      have h2 : (j : Int) * j - 1 ≤ 4 * (bonus 1 (j + 1) : Int) ∧ ((j : Int) % 2 = 0 → (j : Int) * j ≤ 4 * (bonus 1 (j + 1) : Int)) := by
        rw [h1]
        obtain ⟨q, hq⟩ : ∃ q, j = 2 * q ∨ j = 2 * q + 1 := ⟨j / 2, by omega⟩
        rcases hq with hq | hq
        · have f : j * j = 4 * (q * q) := by rw [hq]; grind
          have f' : (j : Int) * j = ((j * j : Nat) : Int) := by push_cast; rfl
          rw [f', f]; omega
        · have f : j * j = 4 * (q * q + q) + 1 := by rw [hq]; grind
          have f' : (j : Int) * j = ((j * j : Nat) : Int) := by push_cast; rfl
          rw [f', f]; omega
      have h3 : 4 * (j * N) ≤ 4 * (N * N) + 4 * (bonus 1 (j + 1) : Int) := by
        have sq := mul_self_nonneg (2 * N - j)
        rcases (by omega : (j : Int) % 2 = 0 ∨ (j : Int) % 2 = 1) with g | g
        · have := h2.2 g; grind
        · have ne : 2 * N - j ≠ 0 := by omega
          have : 1 ≤ (2 * N - j) * (2 * N - j) := by
            rcases (by omega : 1 ≤ 2 * N - j ∨ 1 ≤ -(2 * N - j)) with f | f
            · have := Int.mul_le_mul f f (by decide) (by omega); omega
            · have := Int.mul_le_mul f f (by decide) (by omega); grind
          grind
      push_cast
      grind

theorem w_zero (m n : Nat) : w m n 0 0 = 0 := by
  have e0 : bonus 0 0 = 0 := rfl
  have e1 : bonus 1 0 = 0 := rfl
  unfold w
  dsimp only
  rw [e0, e1]
  generalize ((m / 3 : Nat) : Int) = x
  generalize ((n / 3 : Nat) : Int) = y
  split
  · simp
  · split <;> simp
/-- the number `w` in terms of the sizes of the groups -/
theorem w_main {m n a b : Nat} (hm : m + 2 = 3 * a) {μ τ β : Int} (hd : (3 * b - n : Int) = μ + τ + β) (hμ : 0 ≤ μ ∧ μ ≤ β) (hτ : 0 ≤ τ ∧ τ ≤ β) (hβ : β ≤ 1) (hn : 3 * b ≤ n + 2) (_ha : 1 ≤ a) (_hb : 1 ≤ b) (k l : Nat) :
    ∃ e e' k' l' : Nat, (e : Int) = β - τ ∧ (e' : Int) = β - μ ∧ w m n k' l' = -(k * (V0 a b β + τ * (a - 1)) + l * (V0 a b β + μ * (a - 1)) + (a - 1) * (k * k - k) + (a - 1) * (l * l - l)) - k * l + (max (bonus e k) (bonus e' l) : Nat) := by
  have m3 : ((m / 3 : Nat) : Int) = a - 1 := by omega
  rcases (by omega : β = 0 ∨ β = 1) with r | r
  · have r1 : μ = 0 := by omega
    have r2 : τ = 0 := by omega
    subst r r1 r2
    refine ⟨0, 0, k, l, rfl, rfl, ?_⟩
    have n3 : ((n / 3 : Nat) : Int) = b := by omega
    unfold w
    dsimp only
    rw [ite_eq_left (by omega), m3, n3]
    unfold V0
    generalize ((max (bonus 0 k) (bonus 0 l) : Nat) : Int) = x
    grind
  · subst r
    have n3 : ((n / 3 : Nat) : Int) = b - 1 := by omega
    rcases (by omega : (μ = 0 ∧ τ = 0) ∨ (μ = 1 ∧ τ = 0) ∨ (μ = 0 ∧ τ = 1)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨1, 1, k, l, rfl, rfl, ?_⟩
      unfold w
      dsimp only
      rw [ite_eq_right (by omega), ite_eq_right (by omega), m3, n3]
      unfold V0
      generalize ((max (bonus 1 k) (bonus 1 l) : Nat) : Int) = x
      grind
    · refine ⟨1, 0, k, l, rfl, rfl, ?_⟩
      unfold w
      dsimp only
      rw [ite_eq_right (by omega), ite_eq_left (by omega), m3, n3]
      unfold V0
      generalize ((max (bonus 1 k) (bonus 0 l) : Nat) : Int) = x
      grind
    · refine ⟨0, 1, l, k, rfl, rfl, ?_⟩
      unfold w
      dsimp only
      rw [ite_eq_right (by omega), ite_eq_left (by omega), m3, n3, Nat.max_comm (bonus 1 l)]
      unfold V0
      generalize ((max (bonus 0 k) (bonus 1 l) : Nat) : Int) = x
      grind

section
variable {m n L a b : Nat} {C : Int} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat} {c : Nat} {μ τ β : Int}
/-- the vertices with a wrong edge to `p` are the first ones of their group if the sum of their ranks is as small as possible -/
theorem Main.initial (h : Main C L a b D sb sa c μ τ β) {p1 : Fin m} (hp : ga sa p1 = pl c 2) (lp : lf (LA D sa) p1 = 0)
    (hR : 2 * RR D sb sa p1 = ct (OL (gb sb) (ga sa) (off D sb sa)) * ct (OL (gb sb) (ga sa) (off D sb sa)) - ct (OL (gb sb) (ga sa) (off D sb sa))) :
    ∀ v w, LB D sb v w = true → OL (gb sb) (ga sa) (off D sb sa) w p1 = true → OL (gb sb) (ga sa) (off D sb sa) v p1 = true := by
  have ob := ord_b (D := D) h.few.near.rb
  have ek : ct (OL (gb sb) (ga sa) (off D sb sa)) = su fun q => bi (OL (gb sb) (ga sa) (off D sb sa) q p1) := su_congr fun q => by
    have := only (P := fun p => OL (gb sb) (ga sa) (off D sb sa) q p) (p1 := p1) (fun p r => h.ol_first hp lp r) fun _ => 1
    simp only [Int.mul_one] at this; exact this
  have sq := ob.square (fun q => OL (gb sb) (ga sa) (off D sb sa) q p1) (fun _ => 1) (pl c 1) fun q r => (h.hO q p1 r).1
  simp only [Int.mul_one, Int.one_mul] at sq
  rw [← ek] at sq
  have nn : ∀ w, 0 ≤ bi (OL (gb sb) (ga sa) (off D sb sa) w p1) * su fun v => bi (LB D sb v w) * (1 - bi (OL (gb sb) (ga sa) (off D sb sa) v p1)) := fun w =>
    Int.mul_nonneg (bi_nonneg _) (su_nonneg fun v => Int.mul_nonneg (bi_nonneg _) (by have := (bi_01 (OL (gb sb) (ga sa) (off D sb sa) v p1)).2; omega))
  have z : (su fun w => bi (OL (gb sb) (ga sa) (off D sb sa) w p1) * su fun v => bi (LB D sb v w) * (1 - bi (OL (gb sb) (ga sa) (off D sb sa) v p1))) = 0 := by
    have e : (su fun w => bi (OL (gb sb) (ga sa) (off D sb sa) w p1) * su fun v => bi (LB D sb v w) * (1 - bi (OL (gb sb) (ga sa) (off D sb sa) v p1))) =
        RR D sb sa p1 - su fun w => bi (OL (gb sb) (ga sa) (off D sb sa) w p1) * su fun v => bi (LB D sb v w) * bi (OL (gb sb) (ga sa) (off D sb sa) v p1) := by
      unfold RR lf
      rw [← su_sub]
      refine su_congr fun w => ?_
      rw [← Int.mul_sub, ← su_sub]
      exact congrArg (_ * ·) (su_congr fun v => by grind)
    rw [e]; omega
  intro v w r ow
  cases ov : OL (gb sb) (ga sa) (off D sb sa) v p1
  · exfalso
    have k1 := su_ge nn w
    rw [z, ow, bi_true (p := true) rfl, Int.one_mul] at k1
    have k2 := su_ge (F := fun v => bi (LB D sb v w) * (1 - bi (OL (gb sb) (ga sa) (off D sb sa) v p1))) (fun v => Int.mul_nonneg (bi_nonneg _) (by have := (bi_01 (OL (gb sb) (ga sa) (off D sb sa) v p1)).2; omega)) v
    rw [r, ov, bi_true (p := true) rfl, bi_false (p := false) rfl] at k2
    omega
  · rfl

/-- if the number of cells is not zero, there is a cell -/
theorem Fine.exists_cell {p s : Fin m} (h : Fine C L a b D sb sa c μ τ β p s) (g : 1 ≤ su fun t => bi (LA D sa p t) * sig (gb sb) (ga sa) (off D sb sa) t) :
    ∃ v t, gb sb v = pl c 2 ∧ LA D sa p t = true ∧ off D sb sa v t = 2 := by
  by_cases H : ∃ v t, gb sb v = pl c 2 ∧ LA D sa p t = true ∧ off D sb sa v t = 2
  · exact H
  · exfalso
    have z : (su fun t => bi (LA D sa p t) * sig (gb sb) (ga sa) (off D sb sa) t) = 0 := su_zero fun t => by
      cases r : LA D sa p t
      · exact Int.zero_mul _
      · have it := ((ord_a (D := D) h.main.few.near.ra).grp p t r).symm.trans h.hp
        have e : sig (gb sb) (ga sa) (off D sb sa) t = 0 := su_zero fun v => bi_false (Bool.eq_false_iff.2 fun q => by
          have q := Bool.and_eq_true_iff.1 q
          exact H ⟨v, t, (beq_iff.1 q.1).trans it, r, beq_iff.1 q.2⟩)
        rw [e, Int.mul_zero]
    omega
/-- there are no cells on both sides -/
theorem Fine.one_side {p s : Fin m} (F1 : Fine C L a b D sb sa c μ τ β p s) (F2 : Fine C L a b (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) (2 - c) τ μ β s p) :
    (su fun t => bi (LA D sa p t) * sig (gb sb) (ga sa) (off D sb sa) t) = 0 ∨
      (su fun t => bi (LA (Stable.mir D) (fun s => 6 - sa s) s t) * sig (gb fun v => 6 - sb v) (ga fun s => 6 - sa s) (off (Stable.mir D) (fun v => 6 - sb v) fun s => 6 - sa s) t) = 0 := by
  have hN := F1.main.few.near
  have g1 : 0 ≤ su fun t => bi (LA D sa p t) * sig (gb sb) (ga sa) (off D sb sa) t := su_nonneg fun t => Int.mul_nonneg (bi_nonneg _) (su_nonneg fun _ => bi_nonneg _)
  have g2 : 0 ≤ su fun t => bi (LA (Stable.mir D) (fun s => 6 - sa s) s t) * sig (gb fun v => 6 - sb v) (ga fun s => 6 - sa s) (off (Stable.mir D) (fun v => 6 - sb v) fun s => 6 - sa s) t :=
    su_nonneg fun t => Int.mul_nonneg (bi_nonneg _) (su_nonneg fun _ => bi_nonneg _)
  rcases (by omega : (su fun t => bi (LA D sa p t) * sig (gb sb) (ga sa) (off D sb sa) t) = 0 ∨ 1 ≤ su fun t => bi (LA D sa p t) * sig (gb sb) (ga sa) (off D sb sa) t) with e1 | e1
  · exact Or.inl e1
  rcases (by omega : (su fun t => bi (LA (Stable.mir D) (fun s => 6 - sa s) s t) * sig (gb fun v => 6 - sb v) (ga fun s => 6 - sa s) (off (Stable.mir D) (fun v => 6 - sb v) fun s => 6 - sa s) t) = 0 ∨
    1 ≤ su fun t => bi (LA (Stable.mir D) (fun s => 6 - sa s) s t) * sig (gb fun v => 6 - sb v) (ga fun s => 6 - sa s) (off (Stable.mir D) (fun v => 6 - sb v) fun s => 6 - sa s) t) with e2 | e2
  · exact Or.inr e2
  exfalso
  obtain ⟨z, t, h1, h2, h3⟩ := F1.exists_cell e1
  obtain ⟨z', t', h1', h2', h3'⟩ := F2.exists_cell e2
  obtain ⟨v, v1, v2, v3⟩ := F1.free h1 h2 h3
  have k := (F2.cell_left h1' h2' h3' (w := v) (by
    have i1 := (by decide : ∀ c, c < 3 → (3 - pl c 2) % 3 = pl (2 - c) 2) c F1.main.hc
    rw [mir_gb hN, v1, i1]) (by rw [mir_surplus hN, mir_lf_b hN]; exact v2)).1
  rw [(mir_b hN v).2.2.2.1, (no_edges.1 v3).1] at k
  exact absurd k (by decide)

/-- **The lower bound in the main case.** -/
theorem Main.lower (h : Main C L a b D sb sa c μ τ β) (z : Big C L a b) (hm : m + 2 = 3 * a) (hn2 : 3 * b ≤ n + 2) :
    ∃ k l : Nat, tri a (3 * a - m) * tri b (3 * b - n) ≤ 4 * (crossings D : Int) + 4 * w m n k l := by
  by_cases H : ∃ k l : Nat, tri a (3 * a - m) * tri b (3 * b - n) ≤ 4 * (crossings D : Int) + 4 * w m n k l
  · exact H
  exfalso
  have H : ∀ k l : Nat, 4 * (crossings D : Int) + 4 * w m n k l < tri a (3 * a - m) * tri b (3 * b - n) := fun k l => Int.not_le.1 fun g => H ⟨k, l, g⟩
  have hN := h.few.near
  have hc := h.hc
  have h' := h.mir
  obtain ⟨P, hP, hP4, hCP, hCP', ha, hL, hPP⟩ := z.sizes
  have PP := Int.mul_le_mul hP4 hP4 (by omega) (by omega)
  have hab := z.hab
  have fe := h.few_edges
  -- the two vertices
  obtain ⟨p, hp, lp⟩ := h.first (by omega)
  obtain ⟨s, hs', ls'⟩ := h'.first (by omega)
  have hs : ga sa s = pl c 1 := by
    have k := mir_ga hN s
    have i1 := (by decide : ∀ c, c < 3 → pl (2 - c) 2 = 2 - pl c 1) c hc
    have := hN.ga_lt s
    have := pl_lt c 1
    rw [hs', i1] at k; omega
  have ls : rg (LA D sa) s = 0 := by rw [mir_lf_a hN] at ls'; exact ls'
  -- the numbers of wrong edges
  obtain ⟨k, hk⟩ : ∃ k : Nat, ct (OL (gb sb) (ga sa) (off D sb sa)) = k := ⟨_, (Int.toNat_of_nonneg fe.1).symm⟩
  obtain ⟨l, hl⟩ : ∃ l : Nat, ct (OR (gb sb) (ga sa) (off D sb sa)) = l := ⟨_, (Int.toNat_of_nonneg fe.2.1).symm⟩
  have sY := rot3 (dev (gb sb) b) hc
  rw [dev_sum (gb_lt sb) b, h.u0, h.u1, h.u2] at sY
  obtain ⟨e, e', k', l', he, he', hw⟩ := w_main (n := n) (b := b) hm (by omega) h.hμ h.hτ h.hβ hn2 (by omega) (by omega) k l
  have parts := h.parts
  have H1 := H k' l'
  have H0 := H 0 0
  rw [w_zero] at H0
  rw [hw] at H1
  rw [hk, hl] at parts
  have x0 := surplus_nonneg (D := D) (sb := sb) (sa := sa) (a := a) (b := b)
  have kl : (0 : Int) ≤ k * l := Int.mul_nonneg (by omega) (by omega)
  -- the surplus is small
  obtain ⟨hT, R1, R2⟩ := h.small z (by omega) (by rw [hk, hl]; omega) hp lp hs' ls'
  obtain ⟨F1, F2⟩ := h.fine (by omega) (by omega) hab hT hp lp hs ls
  have q1 := h.initial hp lp R1
  have q2 := h'.initial hs' ls' (by rw [mir_ctL hN]; exact R2)
  -- both sides
  have s1 := h.side_exact hp lp q1
  have s2 := h'.side_exact hs' ls' q2
  have ix := mir_index hc
  rw [mir_ctL hN, mir_gL hN, mir_SXB hN (pl_lt _ _), ix.1] at s2
  have c1 := F1.cells_cost rfl
  have c2 := F2.cells_cost rfl
  rw [mir_SXA hN (pl_lt _ _), mir_SXB hN (pl_lt _ _), mir_SQR hN (pl_lt _ _), ix.2.1, ix.2.2.1] at c2
  have rot := hN.surplus_rot hc
  have n1 := SXB_nonneg (D := D) (sb := sb) (sa := sa) a (pl c 2)
  have n2 := SXA_nonneg (D := D) (sb := sb) (sa := sa) b c
  have n3 := SXA_nonneg (D := D) (sb := sb) (sa := sa) b (pl c 1)
  have n4 := SXA_nonneg (D := D) (sb := sb) (sa := sa) b (pl c 2)
  have y1 := SQR_nonneg (D := D) (sb := sb) (sa := sa) c
  have y2 := SQR_nonneg (D := D) (sb := sb) (sa := sa) (pl c 1)
  have y3 := SQR_nonneg (D := D) (sb := sb) (sa := sa) (pl c 2)
  have y4 := SQL_nonneg (D := D) (sb := sb) (sa := sa) c
  have y5 := SQL_nonneg (D := D) (sb := sb) (sa := sa) (pl c 1)
  have y6 := SQL_nonneg (D := D) (sb := sb) (sa := sa) (pl c 2)
  -- the values at the two corners
  have r1 : 4 * ((2 * (a : Int) - 2) * (su fun q => bi (OL (gb sb) (ga sa) (off D sb sa) q p) * lf (LB D sb) q)) = 4 * ((a - 1) * (k * k - k)) := by
    have : 2 * (su fun q => bi (OL (gb sb) (ga sa) (off D sb sa) q p) * lf (LB D sb) q) = (k : Int) * k - k := by rw [← hk]; exact R1
    rw [← this]; grind
  have r2 : 4 * ((2 * (a : Int) - 2) * (su fun q => bi (OL (gb fun v => 6 - sb v) (ga fun s => 6 - sa s) (off (Stable.mir D) (fun v => 6 - sb v) fun s => 6 - sa s) q s) * lf (LB (Stable.mir D) fun v => 6 - sb v) q)) = 4 * ((a - 1) * (l * l - l)) := by
    have : 2 * (su fun q => bi (OL (gb fun v => 6 - sb v) (ga fun s => 6 - sa s) (off (Stable.mir D) (fun v => 6 - sb v) fun s => 6 - sa s) q s) * lf (LB (Stable.mir D) fun v => 6 - sb v) q) = (l : Int) * l - l := by rw [← hl]; exact R2
    rw [← this]; grind
  rw [r1, hk] at s1
  rw [r2, hl] at s2
  have m1 := Nat.le_max_left (bonus e k) (bonus e' l)
  have m2 := Nat.le_max_right (bonus e k) (bonus e' l)
  have t1 := h.hμ
  have t2 := h.hτ
  have t3 := h.hβ
  rcases F1.one_side F2 with g | g
  · -- no cells on this side
    rw [g, Int.mul_zero] at s1
    have b1 := bonus_ge he' (k := l) (by omega) (N := su fun t => bi (LA (Stable.mir D) (fun s => 6 - sa s) s t) * sig (gb fun v => 6 - sb v) (ga fun s => 6 - sa s) (off (Stable.mir D) (fun v => 6 - sb v) fun s => 6 - sa s) t)
    omega
  · rw [g, Int.mul_zero] at s2
    have b1 := bonus_ge he (k := k) (by omega) (N := su fun t => bi (LA D sa p t) * sig (gb sb) (ga sa) (off D sb sa) t)
    omega
end
end BookCrossing.Stable
