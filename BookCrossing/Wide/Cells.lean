import BookCrossing.Wide.Table
import BookCrossing.Wide.Zone
/-!
# What the cells at one corner save, for arbitrarily large `n`

A cell is an edge with `f = 2` between `B_{c+2}` and a vertex of `A_{c+2}` after `p`. The first rows (`fro`) are the vertices `t` with less than about `a / 10 ^ 6` vertices before them.
In all other rows the words of `A_{c+2}` pay for the cells. In the first rows `table_cost` counts the cells of the vertices of `zone` (`fz`), and the other cells are left over (`Cor.cells_one`).
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

section
variable {m n L a b : Nat} {R : Int} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat} {c : Nat} {μ τ β : Int} {p s : Fin m}
/-- the first vertices of `A_{c+2}` after `p` -/
def fro (a : Nat) (D : BookDrawing m n 3) (sa : Fin m → Nat) (p t : Fin m) : Bool := LA D sa p t && decide (2400000 * lf (LA D sa) t ≤ a)
/-- the number of cells of `v` in these rows -/
def fc (a : Nat) (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (p : Fin m) (v : Fin n) : Int := su fun t => bi (fro a D sa p t && Nat.beq (off D sb sa v t) 2)
/-- the vertices of `zone` with a cell in these rows, except for those in a pair in the wrong order -/
def fz (a : Nat) (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (c : Nat) (p : Fin m) (v : Fin n) : Bool := zone D sb sa c v && (niv D sb sa v && decide (1 ≤ fc a D sb sa p v))
theorem fro_iff {t : Fin m} : fro a D sa p t = true ↔ LA D sa p t = true ∧ 2400000 * lf (LA D sa) t ≤ a := by
  unfold fro; simp only [Bool.and_eq_true, decide_eq_true_eq]
theorem fz_iff {v : Fin n} : fz a D sb sa c p v = true ↔ zone D sb sa c v = true ∧ niv D sb sa v = true ∧ 1 ≤ fc a D sb sa p v := by
  unfold fz; simp only [Bool.and_eq_true, decide_eq_true_eq]
theorem fc_nonneg (v : Fin n) : 0 ≤ fc a D sb sa p v := su_nonneg fun _ => bi_nonneg _
/-- a vertex has only few cells in the first rows -/
theorem Cor.fc_le (h : Cor R L a b D sb sa c μ τ β p s) (v : Fin n) : 2400000 * fc a D sb sa p v ≤ 3 * a := by
  have oa := ord_a (D := D) h.near.ra
  have z := h.drw.reg.sizes
  have k := oa.few (fro a D sa p) (pl c 2) (fun t r => h.grp_after (fro_iff.1 r).1) (k := 2400000) (K := 2 * a + 2400000) (by decide) (by omega) fun t r => by
    have := (fro_iff.1 r).2; omega
  have k2 : fc a D sb sa p v ≤ su fun t => bi (fro a D sa p t) := su_le fun t => bi_le fun r => (Bool.and_eq_true_iff.1 r).1
  omega
/-- a row that is not one of the first ones pays for its cells -/
theorem late_row {a k ω r : Int} (ha : 0 ≤ a) (hr : 1 ≤ r) (h : a < 2400000 * r) : a * (32 * (k * ω)) ≤ a * (r * (ω * ω)) + 614400000 * (k * k) := by
  refine Int.le_of_mul_le_mul_left (a := r) ?_ (by omega)
  have p1 := Int.mul_nonneg ha (mul_self_nonneg (16 * k - r * ω))
  have p2 := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt h) (mul_self_nonneg k)
  grind
/-- the square of a part of the cells -/
theorem part_sq {x y i Z : Int} (hi : 0 ≤ i) (hZ : 0 ≤ Z) (h : x * y ≤ Z + y * y) : pos (x - i) * pos (y - i) ≤ Z + pos (y - i) * pos (y - i) := by
  rcases pos_cases (y - i) with ⟨g1, g2⟩ | ⟨g1, g2⟩
  · rw [g1, Int.mul_zero, Int.mul_zero]; omega
  · rcases pos_cases (x - i) with ⟨g3, g4⟩ | ⟨g3, g4⟩
    · rw [g3, Int.zero_mul]; have := mul_self_nonneg (pos (y - i)); omega
    · rw [g1, g3]
      rcases (by omega : x ≤ y ∨ y ≤ x) with f | f
      · have := Int.mul_le_mul_of_nonneg_right (by omega : x - i ≤ y - i) (by omega : 0 ≤ y - i); omega
      · have := Int.mul_nonneg hi (by omega : 0 ≤ x - y)
        grind
/-- **What the cells at one corner save.** -/
theorem Cor.cells_one (h : Cor R L a b D sb sa c μ τ β p s) {k : Int} (hk : 0 ≤ k) :
    64 * (k * NL D sb sa p) ≤ 64 * (k * (pos τ * (a - 1))) + 64 * (k * su fun y => bi (Nat.beq (gb sb y) (pl c 2) && !fz a D sb sa c p y) * fc a D sb sa p y) + 8 * PZ a D sb sa (fz a D sb sa c p)
      + SXA D sb sa b (pl c 2) + 1228812800 * (k * k) := by
  have ob := ord_b (D := D) h.near.rb
  have oa := ord_a (D := D) h.near.ra
  have sz := h.drw.reg.sizes
  obtain ⟨z, hz⟩ : ∃ z, z = fz a D sb sa c p := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = fro a D sa p := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : Fin m → Bool, G = fun t => LA D sa p t && !decide (2400000 * lf (LA D sa) t ≤ a) := ⟨_, rfl⟩
  obtain ⟨i, hi⟩ : ∃ i, i = pos τ := ⟨_, rfl⟩
  have i0 : 0 ≤ i ∧ τ ≤ i := by rw [hi]; exact ⟨pos_nonneg _, le_pos _⟩
  obtain ⟨ν, hν⟩ : ∃ ν : Fin m → Int, ν = fun t => pos (rowc z (off D sb sa) 2 t - i) := ⟨_, rfl⟩
  obtain ⟨ω, hω⟩ : ∃ ω : Fin m → Int, ω = fun t => pos (sig (gb sb) (ga sa) (off D sb sa) t - i) := ⟨_, rfl⟩
  obtain ⟨o, ho⟩ : ∃ o : Fin m → Int, o = fun t => su fun y => bi (Nat.beq (gb sb y) (pl c 2) && !z y) * bi (Nat.beq (off D sb sa y t) 2) := ⟨_, rfl⟩
  have zz : ∀ v, z v = true → zone D sb sa c v = true ∧ ∀ t, IV D sb sa v t = false := fun v r => by
    rw [hz] at r; have r := fz_iff.1 r; exact ⟨r.1, niv_iff.1 r.2.1⟩
  have zj : ∀ v, z v = true → gb sb v = pl c 2 := fun v r => (zone_iff.1 (zz v r).1).1
  have Fp : ∀ t, F t = true → LA D sa p t = true ∧ 2400000 * lf (LA D sa) t ≤ a := fun t r => fro_iff.1 (by rw [← hF]; exact r)
  have Fi : ∀ t, F t = true → ga sa t = pl c 2 := fun t r => h.grp_after (Fp t r).1
  have Gp : ∀ t, G t = true → LA D sa p t = true ∧ (a : Int) < 2400000 * lf (LA D sa) t := fun t r => by
    rw [hG] at r
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at r
    exact ⟨r.1, by omega⟩
  have ν0 : ∀ t, 0 ≤ ν t := fun t => by rw [hν]; exact pos_nonneg _
  have ω0 : ∀ t, 0 ≤ ω t := fun t => by rw [hω]; exact pos_nonneg _
  have rl : ∀ t, LA D sa p t = true → rowc z (off D sb sa) 2 t ≤ sig (gb sb) (ga sa) (off D sb sa) t := fun t r => (rowc_le (D := D) (sa := sa) zj (h.grp_after r)).1
  -- the cells of one row
  have a1 : ∀ t, LA D sa p t = true → sig (gb sb) (ga sa) (off D sb sa) t = rowc z (off D sb sa) 2 t + o t := fun t r => by
    rw [ho]
    unfold sig rowc
    rw [← su_add]
    refine su_congr fun y => ?_
    rw [h.grp_after r]
    cases g : z y
    · cases Nat.beq (gb sb y) (pl c 2) <;> cases Nat.beq (off D sb sa y t) 2 <;> rfl
    · rw [zj y g, Nat.beq_refl]; cases Nat.beq (off D sb sa y t) 2 <;> rfl
  have a2 : NL D sb sa p ≤ i * (a - 1) + (su fun t => bi (F t) * ν t) + (su fun t => bi (F t) * o t) + su fun t => bi (G t) * ω t := by
    rw [← h.rest]
    unfold NL rg
    rw [← su_smul, ← su_add, ← su_add, ← su_add]
    refine su_le fun t => ?_
    rw [hF, hG]
    unfold fro
    dsimp only
    cases r : LA D sa p t
    · simp only [Bool.false_and, bi_false (p := false) rfl, Int.zero_mul, Int.mul_zero]; exact Int.le_refl _
    · have e := a1 t r
      have q1 : rowc z (off D sb sa) 2 t ≤ ν t + i := by rw [hν]; dsimp only; unfold pos; omega
      have q2 : sig (gb sb) (ga sa) (off D sb sa) t ≤ ω t + i := by rw [hω]; dsimp only; unfold pos; omega
      cases decide (2400000 * lf (LA D sa) t ≤ (a : Int))
      · simp only [Bool.true_and, Bool.not_false, bi_false (p := false) rfl, bi_true (p := true) rfl, Int.zero_mul, Int.one_mul, Int.mul_one]; omega
      · simp only [Bool.true_and, Bool.not_true, bi_false (p := false) rfl, bi_true (p := true) rfl, Int.zero_mul, Int.one_mul, Int.mul_one]; omega
  -- the cells outside `z`
  have a3 : (su fun t => bi (F t) * o t) = su fun y => bi (Nat.beq (gb sb y) (pl c 2) && !z y) * fc a D sb sa p y := by
    have e1 : (su fun t => bi (F t) * o t) = su fun t => su fun y => bi (Nat.beq (gb sb y) (pl c 2) && !z y) * bi (F t && Nat.beq (off D sb sa y t) 2) := su_congr fun t => by
      rw [ho, ← su_smul]
      exact su_congr fun y => by rw [bi_and (F t)]; exact Int.mul_left_comm _ _ _
    rw [e1, su_comm]
    refine su_congr fun y => ?_
    unfold fc
    rw [su_smul, hF]
  -- the first rows
  have a4 := table_cost oa (kp := F) (i := pl c 2) Fi (ν := ν) (r := lf (LA D sa)) (Z := fun s t => ZZ (LB D sb) z (off D sb sa) s t)
    (fun s t => by rw [hν]; exact part_sq i0.1 (ZZ_nonneg _ _ _ _) (two_rows_simple ob zj (off_lt D sb sa) s t)) (fun t r => by
      have e := su_eq p fun s => bi (LA D sa s t)
      rw [(Fp t r).1, bi_true (p := true) rfl] at e
      rw [← e]
      unfold lf
      rw [← su_add]
      refine su_le fun s => ?_
      by_cases g : p = s
      · subst g
        have : F p = false := Bool.eq_false_iff.2 fun q => by have := (Fp p q).1; rw [oa.irr] at this; exact Bool.noConfusion this
        rw [this, Bool.and_false, bi_false (p := false) rfl, decide_eq_true rfl, bi_true (p := true) rfl]; omega
      · rw [decide_eq_false g, bi_false (p := false) rfl, Int.zero_mul, Int.zero_add]
        exact bi_le fun q => (Bool.and_eq_true_iff.1 q).1) k
  have a5 := h.pz_ge zz Fi
  have a0 : 0 ≤ su fun s => su fun t => bi (LA D sa s t && (F s && F t)) * ZZ (LB D sb) z (off D sb sa) s t := su_nonneg fun _ => su_nonneg fun _ => Int.mul_nonneg (bi_nonneg _) (ZZ_nonneg _ _ _ _)
  have kk0 := mul_self_nonneg k
  -- the other rows
  have a6 : 32 * (k * su fun t => bi (G t) * ω t) ≤ (su fun t => bi (G t) * (lf (LA D sa) t * (ω t * ω t))) + 614400000 * (k * k) := by
    refine Int.le_of_mul_le_mul_left (a := (a : Int)) ?_ (by omega)
    have kk := mul_self_nonneg k
    have k1 : (a : Int) * (32 * (k * su fun t => bi (G t) * ω t)) = su fun t => bi (G t) * (a * (32 * (k * ω t))) := by
      rw [← su_smul, ← su_smul, ← su_smul]; exact su_congr fun t => by grind
    have k2 : (su fun t => bi (G t) * (a * (32 * (k * ω t)))) ≤ su fun t => (a * (bi (G t) * (lf (LA D sa) t * (ω t * ω t))) + bi (LA D sa p t) * (614400000 * (k * k))) := su_le fun t => by
      have k3 := bi_mul_le (p := G t) (x := a * (32 * (k * ω t))) (y := a * (lf (LA D sa) t * (ω t * ω t)) + 614400000 * (k * k)) fun r => late_row (by omega) (by have := (Gp t r).2; omega) (Gp t r).2
      have k4 := Int.mul_le_mul_of_nonneg_right (bi_le (p := G t) (q := LA D sa p t) fun r => (Gp t r).1) (by omega : 0 ≤ 614400000 * (k * k))
      have e := Int.mul_left_comm (bi (G t)) (a : Int) (lf (LA D sa) t * (ω t * ω t))
      rw [Int.mul_add] at k3
      omega
    rw [su_add, su_smul, su_smul'] at k2
    have k3 : (su fun t => bi (LA D sa p t)) = a - 1 := h.rest
    rw [k3] at k2
    rw [k1, Int.mul_add]
    have e : ((a : Int) - 1) * (614400000 * (k * k)) = a * (614400000 * (k * k)) - 614400000 * (k * k) := by grind
    omega
  -- the words
  have a7 : 2 * ((su fun t => bi (F t) * (lf (LA D sa) t * (ν t * ν t))) + su fun t => bi (G t) * (lf (LA D sa) t * (ω t * ω t))) ≤ SXA D sb sa b (pl c 2) := by
    rw [← AA_sum h.near, ← su_add, ← su_smul]
    refine su_le fun t => ?_
    have l0 := lf_nonneg (R := LA D sa) t
    cases r : LA D sa p t
    · have f1 : F t = false := Bool.eq_false_iff.2 fun q => by have := (Fp t q).1; rw [r] at this; exact Bool.noConfusion this
      have f2 : G t = false := Bool.eq_false_iff.2 fun q => by have := (Gp t q).1; rw [r] at this; exact Bool.noConfusion this
      rw [f1, f2, bi_false (p := false) rfl, Int.zero_mul, Int.zero_mul]
      exact Int.mul_nonneg (bi_nonneg _) (AA_nonneg _)
    · obtain ⟨x, hx⟩ : ∃ x, x = pos (sig (gb sb) (ga sa) (off D sb sa) t - τ) := ⟨_, rfl⟩
      have x0 : 0 ≤ x := by rw [hx]; exact pos_nonneg _
      have x1 : ν t ≤ x := by have := rl t r; rw [hν, hx]; dsimp only; unfold pos; omega
      have x2 : ω t ≤ x := by rw [hω, hx]; dsimp only; unfold pos; omega
      have it := h.grp_after r
      have w : lf (LA D sa) t * (2 * (x * (x + 1))) ≤ AA b D sb sa t := by
        unfold AA lf
        rw [← su_smul']
        exact su_le fun s => bi_mul_le fun q => by rw [hx]; exact h.XA_low q ((oa.grp s t q).trans it)
      have xx := Int.mul_nonneg l0 (by omega : 0 ≤ 2 * x)
      have e : lf (LA D sa) t * (2 * (x * (x + 1))) = 2 * (lf (LA D sa) t * (x * x)) + lf (LA D sa) t * (2 * x) := by grind
      have y1 := Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul x1 x1 (ν0 t) x0) l0
      have y2 := Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul x2 x2 (ω0 t) x0) l0
      have y3 := Int.mul_nonneg l0 (mul_self_nonneg x)
      have one : bi (F t) + bi (G t) = 1 := by
        rw [hF, hG]; unfold fro; dsimp only; rw [r]; cases decide (2400000 * lf (LA D sa) t ≤ (a : Int)) <;> rfl
      rw [it, Nat.beq_refl, bi_true (p := true) rfl, Int.one_mul]
      have g1 := bi_nonneg (F t)
      have g2 := bi_nonneg (G t)
      rcases (by omega : (bi (F t) = 1 ∧ bi (G t) = 0) ∨ (bi (F t) = 0 ∧ bi (G t) = 1)) with ⟨g3, g4⟩ | ⟨g3, g4⟩ <;> rw [g3, g4, Int.one_mul, Int.zero_mul] <;> omega
  -- all together
  rw [a3] at a2
  have a8 := Int.mul_le_mul_of_nonneg_left a2 hk
  rw [Int.mul_add, Int.mul_add, Int.mul_add] at a8
  rw [← hz, ← hi]
  omega
end
end BookCrossing.Stable
