import BookCrossing.Wide.Cells
import BookCrossing.Wide.Columns
/-!
# Both corners, for arbitrarily large `n`

The cells outside `zone` are paid by the typical vertices of `B_{c+2}`, and the cells of the vertices in pairs in the wrong order are paid by these pairs (`Cor.cells_two`).
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

/-- `10 ^ 24` -/
local notation "𝓔" => (1000000000000000000000000 : Int)

section
variable {m n L a b : Nat} {R : Int} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat} {c : Nat} {μ τ β : Int} {p s : Fin m}
/-- the vertices of `B_{c+2}` with a cell in the first rows at a corner to whose zone they do not belong -/
def fb (a : Nat) (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (c : Nat) (p s : Fin m) (y : Fin n) : Bool :=
  (Nat.beq (gb sb y) (pl c 2) && niv D sb sa y) && ((decide (1 ≤ fc a D sb sa p y) && !zone D sb sa c y) ||
    (decide (1 ≤ fc a (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) s y) && !zone (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) (2 - c) y))
/-- the typical vertices in no pair in the wrong order -/
def fty (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (c : Nat) (p s : Fin m) (v : Fin n) : Bool := typ D sb sa c p s v && niv D sb sa v

theorem mir_niv (h : Close L a b D sb sa) (v : Fin n) : niv (mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) v = niv D sb sa v := by
  unfold niv
  rw [su_congr fun t => congrArg bi (mir_IV h v t)]
theorem Cor.fty_many (h : Cor R L a b D sb sa c μ τ β p s) : 87 * (b : Int) ≤ 100 * su fun v => bi (fty D sb sa c p s v) := by
  have k1 := h.typ_many
  have k2 := h.drw.inv_few
  have z := h.drw.reg.sizes
  have k3 : (su fun v => bi (typ D sb sa c p s v)) ≤ (su fun v => bi (fty D sb sa c p s v)) + su fun v => su fun t => bi (IV D sb sa v t) := by
    rw [← su_add]
    refine su_le fun v => ?_
    have n0 : 0 ≤ su fun t => bi (IV D sb sa v t) := su_nonneg fun _ => bi_nonneg _
    unfold fty
    cases e : niv D sb sa v
    · have := niv_not e
      have := (bi_01 (typ D sb sa c p s v)).2
      have := bi_nonneg (typ D sb sa c p s v && false)
      omega
    · rw [Bool.and_true]; omega
  omega
/-- typical vertices have no cells -/
theorem Cor.typ_fc (h : Cor R L a b D sb sa c μ τ β p s) {v : Fin n} (r : typ D sb sa c p s v = true) : fc a D sb sa p v = 0 := su_zero fun t => bi_false (Bool.eq_false_iff.2 fun q => by
  unfold typ at r
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff] at r
  have q := Bool.and_eq_true_iff.1 q
  have pt := (fro_iff.1 q.1).1
  have := wrR_zero r.2.1 pt ((h.grp_after pt).trans r.1.symm)
  rw [this] at q
  exact Bool.noConfusion q.2)
/-- the vertices in `zone` have no cells at the other corner -/
theorem Cor.zone_fc (h : Cor R L a b D sb sa c μ τ β p s) {v : Fin n} (r : zone D sb sa c v = true) : fc a (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) s v = 0 := by
  obtain ⟨r1, _, r3⟩ := zone_iff.1 r
  have jv := beq_iff.1 ((mir_two h.near h.hc v).trans (beq_iff.2 r1))
  have k : fc a (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) s v ≤ rho' (gb fun v => 6 - sb v) (ga fun s => 6 - sa s) (off (Stable.mir D) (fun v => 6 - sb v) fun s => 6 - sa s) v := su_le fun t => bi_le fun q => by
    have q := Bool.and_eq_true_iff.1 q
    exact Bool.and_eq_true_iff.2 ⟨beq_iff.2 ((h.mir.grp_after (fro_iff.1 q.1).1).trans jv.symm), q.2⟩
  rw [(mir_b h.near v).2.1, r3] at k
  have := fc_nonneg (a := a) (D := Stable.mir D) (sb := fun v => 6 - sb v) (sa := fun s => 6 - sa s) (p := s) v
  omega
/-- a vertex with a cell pays for each typical vertex, or it is in `zone` -/
theorem Cor.pay_fc (h : Cor R L a b D sb sa c μ τ β p s) {y v : Fin n} (jy : gb sb y = pl c 2) (iy : niv D sb sa y = true) (ky : 1 ≤ fc a D sb sa p y) (zy : zone D sb sa c y = false) (tv : typ D sb sa c p s v = true) (iv : niv D sb sa v = true) :
    4 ≤ KU a D sb sa y v := by
  obtain ⟨t, ht⟩ := su_exists ky
  have ht := Bool.and_eq_true_iff.1 ht
  rcases h.pay jy (fro_iff.1 ht.1).1 (beq_iff.1 ht.2) tv (niv_iff.1 iy) (niv_iff.1 iv) with g | g
  · exact Int.le_trans g (CT_le y v)
  · rw [zone_iff.2 ⟨jy, g.2.1, g.2.2⟩] at zy; exact Bool.noConfusion zy
/-- the vertices that pay for all typical vertices -/
theorem Cor.fb_pay (h : Cor R L a b D sb sa c μ τ β p s) {y : Fin n} (r : fb a D sb sa c p s y = true) : (b : Int) ≤ 16 * su fun v => bi (fty D sb sa c p s v) * KU a D sb sa y v := by
  have k1 := h.fty_many
  have k2 : 4 * (su fun v => bi (fty D sb sa c p s v)) ≤ su fun v => bi (fty D sb sa c p s v) * KU a D sb sa y v := by
    rw [← su_smul]
    refine su_le fun v => ?_
    rw [Int.mul_comm]
    refine bi_mul_le fun tv => ?_
    obtain ⟨tv, iv⟩ := Bool.and_eq_true_iff.1 tv
    unfold fb at r
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff, Bool.not_eq_true'] at r
    obtain ⟨⟨jy, iy⟩, r | r⟩ := r
    · exact h.pay_fc jy iy r.1 r.2 tv iv
    · have g := h.mir.pay_fc (beq_iff.1 ((mir_two h.near h.hc y).trans (beq_iff.2 jy))) ((mir_niv h.near y).trans iy) r.1 r.2 ((mir_typ h.near h.hc v).trans tv) ((mir_niv h.near v).trans iv)
      rw [mir_KU h.near] at g; exact g
  omega
/-- the numbers for the cells of one vertex -/
theorem few_cells {a b k l K x y : Int} (hk : 0 ≤ k) (hl : 0 ≤ l) (kl : k + l ≤ K) (ha : 0 ≤ a) (aK : a * K ≤ 12000 * b) (hb : 0 ≤ b) (hx : 2400000 * x ≤ 3 * a) (hy : 2400000 * y ≤ 3 * a) : 64 * (k * x) + 64 * (l * y) ≤ b := by
  have p1 := Int.mul_le_mul_of_nonneg_left hx hk
  have p2 := Int.mul_le_mul_of_nonneg_left hy hl
  have p3 := Int.mul_le_mul_of_nonneg_left kl ha
  have e1 : ∀ k x : Int, k * (2400000 * x) = 2400000 * (k * x) := fun k x => Int.mul_left_comm _ _ _
  have e2 : ∀ k : Int, k * (3 * a) = 3 * (a * k) := fun k => by grind
  rw [e1, e2] at p1 p2
  rw [Int.mul_add] at p3
  omega
/-- **What all cells save.** The last term belongs to the pairs in the wrong order. -/
theorem Cor.cells_two (h : Cor R L a b D sb sa c μ τ β p s) {k l K : Int} (hk : 0 ≤ k) (hl : 0 ≤ l) (kl : k + l ≤ K) (aK : a * K ≤ 12000 * b) :
    64 * (k * NL D sb sa p) + 64 * (l * NL (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) s) ≤ 64 * (k * (pos τ * (a - 1))) + 64 * (l * (pos μ * (a - 1)))
      + 16 * (SXB D sb sa a (pl c 2) + 4 * SQR D sb sa (pl c 2) + 4 * SQL D sb sa (pl c 1)) + SXA D sb sa b (pl c 2) + SXA D sb sa b (pl c 1) + 1228812800 * (k * k) + 1228812800 * (l * l)
      + 16 * su fun q => su fun p => bi (IV D sb sa q p) * TV (IV D sb sa) (gb sb) (ga sa) (off D sb sa) q p := by
  have hN := h.near
  have h' := h.mir
  have ix := mir_index h.hc
  have sz := h.drw.reg.sizes
  have s1 := h.cells_one hk
  have s2 := h'.cells_one hl
  rw [mir_SXA hN (pl_lt _ _), ix.2.1] at s2
  have none' : ∀ v, fc a (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) s v = 0 → fz a (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) (2 - c) s v = false := fun v e => Bool.eq_false_iff.2 fun q => by
    have := (fz_iff.1 q).2.2; omega
  have co := h.columns (z1 := fz a D sb sa c p) (z2 := fz a (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) (2 - c) s) (B := fb a D sb sa c p s) (T := fty D sb sa c p s)
    (fun v r => by
      have r := (Bool.and_eq_true_iff.1 r).1
      have e1 := h.typ_fc r
      have e2 := h'.typ_fc ((mir_typ hN h.hc v).trans r)
      refine ⟨Bool.eq_false_iff.2 fun q => by have := (fz_iff.1 q).2.2; omega, none' v e2, ?_⟩
      unfold fb
      rw [e1, e2]
      cases (Nat.beq (gb sb v) (pl c 2) && niv D sb sa v) <;> rfl)
    (fun v r => none' v (h.zone_fc (fz_iff.1 r).1)) (fun v r => (zone_iff.1 (fz_iff.1 r).1).1) (fun v r => beq_iff.1 ((mir_two hN h.hc v).symm.trans (beq_iff.2 (zone_iff.1 (fz_iff.1 r).1).1)))
    fun v r => by have r := (Bool.and_eq_true_iff.1 r).1; unfold typ at r; exact beq_iff.1 (Bool.and_eq_true_iff.1 r).1
  -- the other cells
  have rest : 64 * (k * su fun y => bi (Nat.beq (gb sb y) (pl c 2) && !fz a D sb sa c p y) * fc a D sb sa p y)
      + 64 * (l * su fun y => bi (Nat.beq (gb (fun v => 6 - sb v) y) (pl (2 - c) 2) && !fz a (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) (2 - c) s y) * fc a (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) s y) ≤
      16 * (su fun y => bi (fb a D sb sa c p s y) * su fun v => bi (fty D sb sa c p s v) * KU a D sb sa y v) + b * su fun y => su fun t => bi (IV D sb sa y t) := by
    rw [← su_smul, ← su_smul, ← su_smul, ← su_smul, ← su_smul, ← su_smul, ← su_add, ← su_add]
    refine su_le fun y => ?_
    have f0 := fc_nonneg (a := a) (D := D) (sb := sb) (sa := sa) (p := p) y
    have f0' := fc_nonneg (a := a) (D := Stable.mir D) (sb := fun v => 6 - sb v) (sa := fun s => 6 - sa s) (p := s) y
    have few := few_cells hk hl kl (by omega : 0 ≤ (a : Int)) aK (by omega) (h.fc_le y) (h'.fc_le y)
    have n1 : 0 ≤ su fun v => bi (fty D sb sa c p s v) * KU a D sb sa y v := su_nonneg fun v => Int.mul_nonneg (bi_nonneg _) (KU_nonneg _ _)
    have n2 : 0 ≤ (b : Int) * su fun t => bi (IV D sb sa y t) := Int.mul_nonneg (by omega) (su_nonneg fun _ => bi_nonneg _)
    have n3 := Int.mul_nonneg hk f0
    have n4 := Int.mul_nonneg hl f0'
    have n5 := Int.mul_nonneg (bi_nonneg (fb a D sb sa c p s y)) n1
    have part : ∀ (B : Bool) (k x : Int), 0 ≤ k * x → 64 * (k * (bi B * x)) ≤ 64 * (k * x) := fun B k x e => by
      cases B
      · rw [bi_false (p := false) rfl, Int.zero_mul, Int.mul_zero]; omega
      · rw [bi_true (p := true) rfl, Int.one_mul]; exact Int.le_refl _
    have q1 := part (Nat.beq (gb sb y) (pl c 2) && !fz a D sb sa c p y) _ _ n3
    have q2 := part (Nat.beq (gb (fun v => 6 - sb v) y) (pl (2 - c) 2) && !fz a (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) (2 - c) s y) _ _ n4
    cases iy : niv D sb sa y
    · have := Int.mul_le_mul_of_nonneg_left (niv_not iy) (by omega : 0 ≤ (b : Int)); omega
    · cases g : fb a D sb sa c p s y
      · -- there are no such cells
        rw [bi_false (p := false) rfl, Int.zero_mul, mir_two hN h.hc]
        have z1 : ∀ (B Z : Bool) (x : Int), 0 ≤ x → (B = true → 1 ≤ x → Z = true) → bi (B && !Z) * x = 0 := fun B Z x x0 e => by
          cases B
          · exact Int.zero_mul _
          · rcases (by omega : x = 0 ∨ 1 ≤ x) with f | f
            · rw [f, Int.mul_zero]
            · rw [e rfl f]; exact Int.zero_mul _
        have nf : ∀ Z : Bool, (!Z) = false → Z = true := by decide
        unfold fb at g
        rw [iy, Bool.and_true] at g
        rw [z1 _ _ _ f0 fun jy f => by
            rw [jy, decide_eq_true f, Bool.true_and, Bool.true_and] at g
            have g := (Bool.or_eq_false_iff.1 g).1
            exact fz_iff.2 ⟨nf _ g, iy, f⟩,
          z1 _ _ _ f0' fun jy f => by
            rw [jy, decide_eq_true f, Bool.true_and, Bool.true_and] at g
            have g := (Bool.or_eq_false_iff.1 g).2
            exact fz_iff.2 ⟨nf _ g, (mir_niv hN y).trans iy, f⟩]
        rw [Int.mul_zero, Int.mul_zero]; omega
      · have := h.fb_pay g
        rw [bi_true (p := true) rfl, Int.one_mul]; omega
  -- the pairs in the wrong order
  have sw := h.drw.swaps
  have i0 : 0 ≤ su fun q => su fun t => bi (IV D sb sa q t) := su_nonneg fun _ => su_nonneg fun _ => bi_nonneg _
  have bi0 := Int.mul_nonneg (by omega : 0 ≤ (b : Int)) i0
  have sw2 := Int.mul_le_mul_of_nonneg_right (by omega : 1 ≤ (a : Int)) bi0
  rw [← Int.mul_assoc (a : Int)] at sw2
  have p1 : ∀ z : Fin n → Bool, 0 ≤ PZ a D sb sa z := fun z => su_nonneg fun v => su_nonneg fun w => Int.mul_nonneg (bi_nonneg _) (by
    have := XB_nonneg (D := D) (sb := sb) (sa := sa) (a := a) v w
    have := SRW_nonneg (D := D) (sb := sb) (sa := sa) v w
    omega)
  have p2 : ∀ z : Fin n → Bool, 0 ≤ PZ a (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) z := fun z => su_nonneg fun v => su_nonneg fun w => Int.mul_nonneg (bi_nonneg _) (by
    have := XB_nonneg (D := Stable.mir D) (sb := fun v => 6 - sb v) (sa := fun s => 6 - sa s) (a := a) v w
    have := SRW_nonneg (D := Stable.mir D) (sb := fun v => 6 - sb v) (sa := fun s => 6 - sa s) v w
    omega)
  have p1 := p1 (fz a D sb sa c p)
  have p2 := p2 (fz a (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) (2 - c) s)
  omega
end
end BookCrossing.Stable
