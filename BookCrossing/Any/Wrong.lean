import BookCrossing.Any.Defs
import BookCrossing.Stable.Wrong
/-!
# Drawings close to the normal drawing: sizes, and pairs in the wrong order

As `Stable/Wrong.lean`, for all `m` and `n`.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

section
variable {m n L a b : Nat} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat}
theorem NearAny.ga_lt (h : NearAny L a b D sb sa) (s : Fin m) : ga sa s < 3 := by
  unfold ga; have := h.ra s; omega
theorem NearAny.sa_int (h : NearAny L a b D sb sa) (hL : 1000 ≤ L) {i : Nat} (hi : i < 3) : 999 * (a : Int) ≤ 1000 * gs (ga sa) i ∧ 1000 * gs (ga sa) i ≤ 1001 * a := by
  rw [← gs_count]; exact size_int hL (h.sizea i hi).1 (h.sizea i hi).2
theorem NearAny.sb_int (h : NearAny L a b D sb sa) (hL : 1000 ≤ L) {i : Nat} (hi : i < 3) : 999 * (b : Int) ≤ 1000 * gs (gb sb) i ∧ 1000 * gs (gb sb) i ≤ 1001 * b := by
  rw [← gs_count]; exact size_int hL (h.sizeb i hi).1 (h.sizeb i hi).2

/-- wrong pages at a vertex, as sums -/
theorem NearAny.opp_b (h : NearAny L a b D sb sa) (v : Fin n) : (L : Int) * (su fun s => bi (Nat.beq (ga sa s) (pl (gb sb v) 1) && !Nat.beq (off D sb sa v s) 0)) ≤ a :=
  small_int _ (count_su _ _ fun s => by rw [Bool.and_eq_true, beq_iff, not_beq_iff]; rfl) (h.oppb v)
theorem NearAny.opp_a (h : NearAny L a b D sb sa) (s : Fin m) : (L : Int) * (su fun v => bi (Nat.beq (ga sa s) (pl (gb sb v) 1) && !Nat.beq (off D sb sa v s) 0)) ≤ b :=
  small_int _ (count_su _ _ fun v => by rw [Bool.and_eq_true, beq_iff, not_beq_iff]; rfl) (h.oppa s)
theorem NearAny.right_b (h : NearAny L a b D sb sa) (v : Fin n) (g : (b : Int) ≤ 8 * rg (LB D sb) v) : (L : Int) * xr (gb sb) (ga sa) (off D sb sa) v ≤ a :=
  small_int _ (count_su _ _ fun s => by rw [Bool.and_eq_true, beq_iff, not_beq_iff]) (h.rightb v (by
    have := count_su (fun w => lb D sb v w) (fun w => LB D sb v w) fun w => LB_iff v w
    unfold rg at g; omega))
theorem NearAny.left_b (h : NearAny L a b D sb sa) (v : Fin n) (g : (b : Int) ≤ 8 * lf (LB D sb) v) : (L : Int) * xl (gb sb) (ga sa) (off D sb sa) v ≤ a :=
  small_int _ (count_su _ _ fun s => by rw [Bool.and_eq_true, beq_iff, not_beq_iff]; rfl) (h.leftb v (by
    have := count_su (fun w => lb D sb w v) (fun w => LB D sb w v) fun w => LB_iff w v
    unfold lf at g; omega))
theorem NearAny.right_a (h : NearAny L a b D sb sa) (s : Fin m) (g : (a : Int) ≤ 8 * rg (LA D sa) s) : (L : Int) * yr (gb sb) (ga sa) (off D sb sa) s ≤ b :=
  small_int _ (count_su _ _ fun v => by rw [Bool.and_eq_true, beq_iff, not_beq_iff]; rfl) (h.righta s (by
    have := count_su (fun t => la D sa s t) (fun t => LA D sa s t) fun t => LA_iff s t
    unfold rg at g; omega))
theorem NearAny.left_a (h : NearAny L a b D sb sa) (s : Fin m) (g : (a : Int) ≤ 8 * lf (LA D sa) s) : (L : Int) * yl (gb sb) (ga sa) (off D sb sa) s ≤ b :=
  small_int _ (count_su _ _ fun v => by rw [Bool.and_eq_true, beq_iff, not_beq_iff]) (h.lefta s (by
    have := count_su (fun t => la D sa t s) (fun t => LA D sa t s) fun t => LA_iff t s
    unfold lf at g; omega))
theorem NearAny.inv_b (h : NearAny L a b D sb sa) (v : Fin n) : (L : Int) * (su fun s => bi (IV D sb sa v s)) ≤ a := small_int _ (count_su _ _ fun s => IV_iff v s) (h.invb v)
theorem NearAny.inv_a (h : NearAny L a b D sb sa) (s : Fin m) : (L : Int) * (su fun v => bi (IV D sb sa v s)) ≤ b := small_int _ (count_su _ _ fun v => IV_iff v s) (h.inva s)
theorem NearAny.total' (h : NearAny L a b D sb sa) : (L : Int) * (su fun v => su fun s => bi (!Nat.beq (off D sb sa v s) 0)) ≤ a * b := by
  have := small_int (X := su fun v => su fun s => bi (!Nat.beq (off D sb sa v s) 0)) _ (by
    unfold sumFin
    rw [sum_eq_lsum]
    exact lsum_ext (fun v => count_su _ _ fun s => not_beq_iff) _) h.total
  rwa [Int.natCast_mul] at this

/-! ## Pairs in the wrong order -/


theorem NearAny.swap_b (h : NearAny L a b D sb sa) (hL : 1000 ≤ L) (hb : 100 ≤ b) {q : Fin n} {p : Fin m} (hq : IV D sb sa q p = true) :
    (L : Int) * (su fun t => bi (!Nat.beq (ga sa t) (ga sa p) && !Nat.beq (off D sb sa q t) 0)) ≤ 2 * a := by
  have hv := (IV_iff q p).1 hq
  have o := ord_b (D := D) h.rb
  have i1 := h.inv_a p
  have i2 := small_1000 hL (su_nonneg fun _ => bi_nonneg _) i1
  have size := (h.sb_int hL (gb_lt sb q)).1
  have o1 := h.opp_b q
  have jq := gb_lt sb q
  have key : ∀ X : Int, (L : Int) * X ≤ a → (su fun t => bi (!Nat.beq (ga sa t) (ga sa p) && !Nat.beq (off D sb sa q t) 0)) ≤ (su fun s => bi (Nat.beq (ga sa s) (pl (gb sb q) 1) && !Nat.beq (off D sb sa q s) 0)) + X →
      (L : Int) * (su fun t => bi (!Nat.beq (ga sa t) (ga sa p) && !Nat.beq (off D sb sa q t) 0)) ≤ 2 * a := by
    intro X h1 h2
    have h3 := Int.mul_le_mul_of_nonneg_left h2 (by omega : 0 ≤ (L : Int))
    rw [Int.mul_add] at h3; omega
  unfold inv at hv
  rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · -- `p` belongs on the right side of `q`
    have hp : ga sa p = gb sb q := by have := h.rb q; have := h.ra p; unfold ga gb; omega
    have r : rg (LB D sb) q ≤ su fun w => bi (IV D sb sa w p) := su_le fun w => bi_le fun r => (IV_iff w p).2 (by
      have g := (LB_iff q w).1 r
      have := h.ra p; have := h.rb q
      unfold lb at g; unfold inv; omega)
    have g := half o q (by omega) size (by omega)
    refine key _ (h.left_b q g) (two_groups _ _ fun t e => ?_)
    rw [hp] at e
    exact mod_cases (h.ga_lt t) jq e
  · have hp : ga sa p = pl (gb sb q) 2 := by
      have := h.rb q; have := h.ra p
      show sa p / 2 = (sb q / 2 % 3 + 2) % 3
      omega
    have r : lf (LB D sb) q ≤ su fun w => bi (IV D sb sa w p) := su_le fun w => bi_le fun r => (IV_iff w p).2 (by
      have g := (LB_iff w q).1 r
      have := h.ra p; have := h.rb q
      unfold lb at g; unfold inv; omega)
    have g := half o.rev q (by omega) size (Int.le_trans (Int.mul_le_mul_of_nonneg_left r (by omega)) (by omega))
    refine key _ (h.right_b q g) (two_groups _ _ fun t e => ?_)
    rw [hp] at e
    have := h.ga_lt t
    have e : ga sa t ≠ (gb sb q + 2) % 3 := e
    show ga sa t = (gb sb q + 1) % 3 ∨ ga sa t = gb sb q
    omega

theorem NearAny.swap_a (h : NearAny L a b D sb sa) (hL : 1000 ≤ L) (ha : 100 ≤ a) {q : Fin n} {p : Fin m} (hq : IV D sb sa q p = true) :
    (L : Int) * (su fun w => bi (!Nat.beq (gb sb w) (gb sb q) && !Nat.beq (off D sb sa w p) 0)) ≤ 2 * b := by
  have hv := (IV_iff q p).1 hq
  have o := ord_a (D := D) h.ra
  have i1 := h.inv_b q
  have i2 := small_1000 hL (su_nonneg fun _ => bi_nonneg _) i1
  have size := (h.sa_int hL (h.ga_lt p)).1
  have ip := h.ga_lt p
  have o1 : (L : Int) * (su fun w => bi (Nat.beq (gb sb w) (pl (ga sa p) 2) && !Nat.beq (off D sb sa w p) 0)) ≤ b := by
    refine Int.le_trans (Int.mul_le_mul_of_nonneg_left (su_le fun w => bi_le fun r => ?_) (by omega)) (h.opp_a p)
    rw [Bool.and_eq_true, beq_iff] at r ⊢
    refine ⟨?_, r.2⟩
    have g := r.1
    have g : gb sb w = (ga sa p + 2) % 3 := g
    show ga sa p = (gb sb w + 1) % 3
    omega
  have key : ∀ X : Int, (L : Int) * X ≤ b → (su fun w => bi (!Nat.beq (gb sb w) (gb sb q) && !Nat.beq (off D sb sa w p) 0)) ≤ (su fun w => bi (Nat.beq (gb sb w) (pl (ga sa p) 2) && !Nat.beq (off D sb sa w p) 0)) + X →
      (L : Int) * (su fun w => bi (!Nat.beq (gb sb w) (gb sb q) && !Nat.beq (off D sb sa w p) 0)) ≤ 2 * b := by
    intro X h1 h2
    have h3 := Int.mul_le_mul_of_nonneg_left h2 (by omega : 0 ≤ (L : Int))
    rw [Int.mul_add] at h3; omega
  unfold inv at hv
  rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hp : gb sb q = ga sa p := by have := h.rb q; have := h.ra p; unfold ga gb; omega
    have r : lf (LA D sa) p ≤ su fun t => bi (IV D sb sa q t) := su_le fun t => bi_le fun r => (IV_iff q t).2 (by
      have g := (LA_iff t p).1 r
      unfold la at g; unfold inv; omega)
    have g := half o.rev p (by omega) size (Int.le_trans (Int.mul_le_mul_of_nonneg_left r (by omega)) (by omega))
    refine key _ (h.right_a p g) (two_groups _ _ fun w e => ?_)
    rw [hp] at e
    exact (mod_cases (gb_lt sb w) ip e).symm
  · have hp : gb sb q = pl (ga sa p) 1 := by
      have := h.rb q; have := h.ra p
      show sb q / 2 % 3 = (sa p / 2 + 1) % 3
      omega
    have r : rg (LA D sa) p ≤ su fun t => bi (IV D sb sa q t) := su_le fun t => bi_le fun r => (IV_iff q t).2 (by
      have g := (LA_iff p t).1 r
      unfold la at g; unfold inv; omega)
    have g := half o p (by omega) size (by omega)
    refine key _ (h.left_a p g) (two_groups _ _ fun w e => ?_)
    rw [hp] at e
    have := gb_lt sb w
    have e : gb sb w ≠ (ga sa p + 1) % 3 := e
    show gb sb w = (ga sa p + 2) % 3 ∨ gb sb w = ga sa p
    omega

/-- **The terms of a pair in the wrong order have a sum of at least 0.** -/
theorem NearAny.swap (h : NearAny L a b D sb sa) (hm : m ≤ 3 * a) (hn : n ≤ 3 * b) (hL : 1000 ≤ L) (ha : 100 ≤ a) (hb : 100 ≤ b) (q : Fin n) (p : Fin m) (hq : IV D sb sa q p = true) :
    0 ≤ TV (IV D sb sa) (gb sb) (ga sa) (off D sb sa) q p := by
  have hF := h.swap_b hL hb hq
  have hG := h.swap_a hL ha hq
  have jq := gb_lt sb q
  have ip := h.ga_lt p
  have lt : ∀ x d, pl x d < 3 := fun x d => Nat.mod_lt _ (by decide)
  have e1 : TV (IV D sb sa) (gb sb) (ga sa) (off D sb sa) q p =
      (su fun w => su fun t => psV (gb sb q) (gb sb w) (ga sa p) (ga sa t) (off D sb sa w p) (off D sb sa q t)) -
      (su fun w => su fun t => psD (gb sb q) (gb sb w) (ga sa p) (ga sa t) (off D sb sa w t) (off D sb sa w p) (off D sb sa q t) (IV D sb sa w t) (IV D sb sa w p) (IV D sb sa q t)) -
      su fun w : Fin n => su fun t : Fin m => bi (decide (q = w)) + bi (decide (p = t)) := by
    unfold TV
    rw [← su_sub, ← su_sub]
    exact su_congr fun w => by rw [← su_sub, ← su_sub]
  have part : ∀ {n : Nat} (N g : Fin n → Nat) (c : Nat), (∀ w, g w < 3) → (su fun w => bi (Nat.beq (N w) c && Nat.beq (g w) 0)) + (su fun w => bi (Nat.beq (N w) c && Nat.beq (g w) 1)) + (su fun w => bi (Nat.beq (N w) c && Nat.beq (g w) 2)) = gs N c := by
    intro n N g c hg
    unfold gs
    rw [← su_add, ← su_add]
    refine su_congr fun w => ?_
    have := three_groups (hg w)
    rw [bi_and, bi_and, bi_and, ← Int.mul_add, ← Int.mul_add, this, Int.mul_one]
  rw [e1, sum_psV, sum_psD, sum_diag]
  have i1 : (L : Int) * (su fun w => su fun t => bi (IV D sb sa w t)) ≤ 3 * ((a : Int) * b) := by
    rw [← su_smul]
    refine Int.le_trans (su_le fun w => h.inv_b w) ?_
    rw [su_const]
    have := Int.mul_le_mul_of_nonneg_left (by omega : (n : Int) ≤ 3 * b) (by omega : 0 ≤ (a : Int))
    grind
  have := swap_ineq (a := a) (b := b) (L := L) (by omega) (by omega) (by omega) (h.sb_int hL jq) (h.sb_int hL (lt (gb sb q) 1)) (h.sb_int hL (lt (gb sb q) 2)) (h.sa_int hL ip) (h.sa_int hL (lt (ga sa p) 1)) (h.sa_int hL (lt (ga sa p) 2))
    (part (gb sb) (fun w => off D sb sa w p) (gb sb q) fun w => off_lt D sb sa w p) (part (ga sa) (fun t => off D sb sa q t) (ga sa p) fun t => off_lt D sb sa q t)
    (su_nonneg fun _ => bi_nonneg _) (su_nonneg fun _ => bi_nonneg _) (su_nonneg fun _ => bi_nonneg _) (su_nonneg fun _ => bi_nonneg _) (su_nonneg fun _ => bi_nonneg _) (su_nonneg fun _ => bi_nonneg _)
    h.total' i1 hF hG (h.inv_a p) (h.inv_b q)
  have cn : (n : Int) ≤ 3 * b := by omega
  have cm : (m : Int) ≤ 3 * a := by omega
  have z1 := Int.mul_le_mul_of_nonneg_right cn (su_nonneg fun t => bi_nonneg (!Nat.beq (ga sa t) (ga sa p) && !Nat.beq (off D sb sa q t) 0))
  have z2 := Int.mul_le_mul_of_nonneg_right cm (su_nonneg fun w => bi_nonneg (!Nat.beq (gb sb w) (gb sb q) && !Nat.beq (off D sb sa w p) 0))
  have z3 := Int.mul_le_mul_of_nonneg_right cm (su_nonneg fun w => bi_nonneg (IV D sb sa w p))
  have z4 := Int.mul_le_mul_of_nonneg_right cn (su_nonneg fun t => bi_nonneg (IV D sb sa q t))
  omega
end
end BookCrossing.Stable
