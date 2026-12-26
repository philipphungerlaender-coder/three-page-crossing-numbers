import BookCrossing.Value.Small
/-!
# One group of the first part with `a - 2` vertices, `m % 3 = n % 3 = 1`
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

/-- What is known about a drawing after the first steps: it is close to the normal drawing, there are at most `M0` wrong edges between opposite groups, no group is too large, no pair is in the wrong order, and `a / b` is between `1 / 2` and `2`. -/
structure Coarse {m n : Nat} (L a b k : Nat) (M0 : Int) (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) : Prop where
  near : NearAny L a b D sb sa
  hk : 1 ≤ k
  hL : 1000000 * k ≤ L
  hm : m + 2 = 3 * a
  hn : n + 2 = 3 * b
  ha : 1200 * k ≤ a
  hb : 1200 * k ≤ b
  xa : excess (ga sa) a = 0
  xb : excess (gb sb) b = 0
  hI : ∀ q p, IV D sb sa q p = false
  hM : MM D sb sa ≤ M0
  a0 : k * (6 * M0 + 28 * (M0 * M0 * M0)) ≤ a
  b0 : k * (6 * M0 + 28 * (M0 * M0 * M0)) ≤ b
  r1 : (a : Int) ≤ k * (2 * a - b)
  r2 : a ≤ k * b
  r1' : (b : Int) ≤ k * (2 * b - a)
  r2' : b ≤ k * a

section
variable {m n L a b k : Nat} {M0 : Int} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat}
theorem kL_edge {c : Nat} (h : kL D sb sa c = 1) : ∃ q p, sL D sb sa c q p = true := by
  by_cases g : ∃ q p, sL D sb sa c q p = true
  · exact g
  · have : kL D sb sa c = 0 := su_zero fun q => su_zero fun p => bi_false (Bool.eq_false_iff.2 fun e => g ⟨q, p, e⟩)
    omega

/-- the group `B_c` has `b` vertices, the other two groups of the second part have `b - 1` -/
theorem Coarse.small_L (h : Coarse L a b k M0 D sb sa) {c : Nat} (hc : c < 3) (t0 : sl (ga sa) a c = 2) (t1 : sl (ga sa) a (pl c 1) = 0) (t2 : sl (ga sa) a (pl c 2) = 0)
    (hu : ∀ j, j < 3 → sl (gb sb) b j ≤ 1) (u0 : sl (gb sb) b c = 0) (u1 : sl (gb sb) b (pl c 1) = 1) (u2 : sl (gb sb) b (pl c 2) = 1) {g : Int} (g1 : (b : Int) - 1 ≤ g) (g2 : 2 * (b : Int) - a - 2 ≤ g) :
    tri a (3 * a - m) * tri b (3 * b - n) ≤ 4 * crossings D + 4 * g := by
  have hk := h.hk; have hL := h.hL; have hm := h.hm; have hn := h.hn; have ha := h.ha; have hb := h.hb
  have w : W0 a b sb c = -(b : Int) + 1 := by unfold W0; rw [u2]; omega
  have q := k_01 (D := D) (sa := sa) (ord_b h.near.rb) (ord_a h.near.ra) c
  rcases q.2 with kl | kl
  · -- no wrong edge at the left corner
    have key := h.near.lower_two hc hk hL (by omega) (by omega) (by omega) (by omega) ha hb h.xa h.xb h.r1 h.r2 h.hM h.a0 t0 t1 t2 hu
    rw [w, kl] at key
    rcases q.1 with q1 | q1 <;> rw [q1] at key <;> omega
  · obtain ⟨q0, p, hs⟩ := kL_edge kl
    have hs' := hs
    unfold sL at hs'
    rw [Bool.and_eq_true, Bool.and_eq_true] at hs'
    have jq := beq_iff.1 hs'.2.1
    have ll := of_decide_eq_true hs'.2.2
    have n1 := lf_nonneg (R := LB D sb) q0
    have n2 := lf_nonneg (R := LA D sa) p
    have ip : ga sa p = pl c 2 := by rw [ol_iff hs'.1, jq, (pl_pl hc).1]
    have E1 : 1 ≤ ea (OL (gb sb) (ga sa) (off D sb sa)) p := ex_su (P := fun q => OL (gb sb) (ga sa) (off D sb sa) q p) hs'.1
    have s := h.near.plus (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [sqd_ones (gb_lt sb) fun j hj => ⟨sl_nonneg h.xb hj, hu j hj⟩, Int.mul_zero] at s
    have v := h.near.val_two hc hk (by omega) (by omega) (by omega) ha hb h.xa h.xb h.r1 h.r2 t0 t1 t2 hu
    have l2 := valR_le (D := D) (sb := sb) (sa := sa) (ord_b h.near.rb) (ord_a h.near.ra) a b
    have fin : ∀ g' : Int, g' ≤ a - 1 → g' ≤ b - 1 → tri a (3 * a - m) * tri b (3 * b - n) + 4 * g' + 4 * (W0 a b sb c * (kR D sb sa c + kL D sb sa c)) + 4 * (kR D sb sa c * kL D sb sa c) ≤ 4 * crossings D := by
      intro g' h1 h2
      have cf := h.near.conflict hm hn h.xa h.xb h.hI hc t0 t1 t2 u0 u1 u2 ip (by omega) E1 h1 h2
      exact final_two (k := k) (by omega) q.1 q.2 (n_nonneg c) h.hM (by omega) v (sumK_le hc) (errs (ord_b h.near.rb) (ord_a h.near.ra) h.near.ga_lt).1 (errs_two h.near c) h.a0
    rw [w, kl] at fin
    rcases Int.le_total (a : Int) b with e | e
    · have := fin (a - 1) (Int.le_refl _) (by omega)
      rcases q.1 with q1 | q1 <;> rw [q1] at this <;> omega
    · have := fin (b - 1) (by omega) (Int.le_refl _)
      rcases q.1 with q1 | q1 <;> rw [q1] at this <;> omega

/-- the group `B_(c+2)` has `b` vertices, the other two groups of the second part have `b - 1` -/
theorem Coarse.small_0 (h : Coarse L a b k M0 D sb sa) {c : Nat} (hc : c < 3) (t0 : sl (ga sa) a c = 2) (t1 : sl (ga sa) a (pl c 1) = 0) (t2 : sl (ga sa) a (pl c 2) = 0)
    (hu : ∀ j, j < 3 → sl (gb sb) b j ≤ 1) (u2 : sl (gb sb) b (pl c 2) = 0) {g : Int} (g1 : (b : Int) - 1 ≤ g) (g2 : 2 * (b : Int) - a - 2 ≤ g) :
    tri a (3 * a - m) * tri b (3 * b - n) ≤ 4 * crossings D + 4 * g := by
  have hk := h.hk; have hL := h.hL; have hm := h.hm; have hn := h.hn; have ha := h.ha; have hb := h.hb
  have w : W0 a b sb c = (a : Int) - b - 1 := by unfold W0; rw [u2]; omega
  have q := k_01 (D := D) (sa := sa) (ord_b h.near.rb) (ord_a h.near.ra) c
  have key := h.near.lower_two hc hk hL (by omega) (by omega) (by omega) (by omega) ha hb h.xa h.xb h.r1 h.r2 h.hM h.a0 t0 t1 t2 hu
  rw [w] at key
  rcases q.1 with q1 | q1 <;> rcases q.2 with q2 | q2 <;> rw [q1, q2] at key <;> omega
end
end BookCrossing.Stable
