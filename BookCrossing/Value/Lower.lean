import BookCrossing.Any.Step5
import BookCrossing.Value.Base
/-!
# The lower bound if `m` leaves the remainder 1 and `n` does not
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

/-- how much better than the construction one can be if `m % 3 = 1` -/
def gain1 (m n : Nat) : Nat :=
  if n % 3 = 1 then max (n / 3) (2 * (n / 3) - m / 3 - 1) else if n % 3 = 2 then 2 * (n / 3) - 1 else 2 * (n / 3) - 2 * (m / 3) - 1

/-- the last step if there are at most `M0` wrong edges -/
theorem final_two {B c V SK E M k1 k2 W a k M0 : Int} (hk : 1 ≤ k) (hk1 : k1 = 0 ∨ k1 = 1) (hk2 : k2 = 0 ∨ k2 = 1) (hN : 0 ≤ M - k1 - k2) (hM : M ≤ M0)
    (h1 : B + 4 * V ≤ 4 * c + 2 * SK + 2 * E) (h2 : a * (M - k1 - k2) + 2 * k * (W * (k1 + k2)) ≤ 2 * k * V) (h3 : SK ≤ 6 * ((M - k1 - k2) * M) - 2 * (k1 * k2))
    (h4 : E ≤ 28 * (M * M * M)) (h5 : M - k1 - k2 = 0 → E = 0) (ha : k * (6 * M0 + 28 * (M0 * M0 * M0)) ≤ a) : B + 4 * (W * (k1 + k2)) + 4 * (k1 * k2) ≤ 4 * c := by
  have M0' : 0 ≤ M := by omega
  generalize hNN : M - k1 - k2 = N at *
  generalize k1 * k2 = P at *
  generalize W * (k1 + k2) = S at *
  by_cases z : N = 0
  · subst z
    have e := h5 rfl
    simp only [Int.mul_zero, Int.zero_mul, Int.zero_add] at h2 h3
    have := Int.le_of_mul_le_mul_left h2 (by omega)
    omega
  · have c1 := cube_le M0' hM
    have c2 := Int.mul_le_mul_of_nonneg_left hM (by omega : 0 ≤ N)
    have c3 := Int.mul_le_mul_of_nonneg_left ha (by omega : 0 ≤ N)
    have Q0 : 0 ≤ M0 * M0 * M0 := Int.mul_nonneg (mul_self_nonneg _) (by omega)
    have c4 : M0 * M0 * M0 ≤ N * (M0 * M0 * M0) := by have := Int.mul_le_mul_of_nonneg_right (by omega : 1 ≤ N) Q0; omega
    have d1 := Int.mul_le_mul_of_nonneg_left h1 (by omega : 0 ≤ k)
    have d2 := Int.mul_le_mul_of_nonneg_left (show 2 * SK + 2 * E ≤ 12 * (N * M0) - 4 * P + 56 * (N * (M0 * M0 * M0)) by omega) (by omega : 0 ≤ k)
    refine Int.le_of_mul_le_mul_left (a := k) ?_ (by omega)
    grind

theorem sqd_ones {n b : Nat} {J : Fin n → Nat} (hJ : ∀ w, J w < 3) (h : ∀ j, j < 3 → 0 ≤ sl J b j ∧ sl J b j ≤ 1) : sqd J b - (3 * b - n) = 0 := by
  have s := sl_sum hJ b
  have e : ∀ j, j < 3 → dev J b j * dev J b j = sl J b j := by
    intro j hj
    have d : dev J b j = -sl J b j := by rw [sl_dev]; omega
    rw [d]
    rcases (by have := h j hj; omega : sl J b j = 0 ∨ sl J b j = 1) with r | r <;> rw [r] <;> rfl
  unfold sqd
  rw [e 0 (by decide), e 1 (by decide), e 2 (by decide)]; omega

section
variable {m n L a b k : Nat} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat}
/-- the number of wrong edges is the sum of the two types -/
theorem mm_two : MM D sb sa = su (eb (OL (gb sb) (ga sa) (off D sb sa))) + su (eb (OR (gb sb) (ga sa) (off D sb sa))) := MM_any
theorem kk_le (c : Nat) : kL D sb sa c ≤ su (eb (OL (gb sb) (ga sa) (off D sb sa))) ∧ kR D sb sa c ≤ su (eb (OR (gb sb) (ga sa) (off D sb sa))) :=
  ⟨su_le fun _ => su_le fun _ => and_le _ _, su_le fun _ => su_le fun _ => and_le _ _⟩
theorem errs_two (h : NearAny L a b D sb sa) (c : Nat) : MM D sb sa - kR D sb sa c - kL D sb sa c = 0 → errB D sb sa + errA D sb sa = 0 := by
  intro e
  have k := k_01 (D := D) (sa := sa) (ord_b h.rb) (ord_a h.ra) c
  have l := kk_le (D := D) (sb := sb) (sa := sa) c
  have t := mm_two (D := D) (sb := sb) (sa := sa)
  exact (errs (ord_b h.rb) (ord_a h.ra) h.ga_lt).2 (by omega) (by omega)
theorem n_nonneg (c : Nat) : 0 ≤ MM D sb sa - kR D sb sa c - kL D sb sa c := by
  have l := kk_le (D := D) (sb := sb) (sa := sa) c
  have t := mm_two (D := D) (sb := sb) (sa := sa)
  omega

/-- **One group of the first part has only `a - 2` vertices.** -/
theorem NearAny.lower_two (h : NearAny L a b D sb sa) {c : Nat} (hc : c < 3) (hk : 1 ≤ k) (hL : 1000000 * k ≤ L) (hm : m ≤ 3 * a) (hn : n ≤ 3 * b) (hm2 : 3 * a ≤ m + 2) (hn2 : 3 * b ≤ n + 2) (ha : 1200 * k ≤ a) (hb : 1200 * k ≤ b)
    (xa : excess (ga sa) a = 0) (xb : excess (gb sb) b = 0) (r1 : (a : Int) ≤ k * (2 * a - b)) (r2 : a ≤ k * b) {M0 : Int} (hM : MM D sb sa ≤ M0) (ha0 : k * (6 * M0 + 28 * (M0 * M0 * M0)) ≤ a)
    (t0 : sl (ga sa) a c = 2) (t1 : sl (ga sa) a (pl c 1) = 0) (t2 : sl (ga sa) a (pl c 2) = 0) (hu : ∀ j, j < 3 → sl (gb sb) b j ≤ 1) :
    tri a (3 * a - m) * tri b (3 * b - n) + 4 * (W0 a b sb c * (kR D sb sa c + kL D sb sa c)) + 4 * (kR D sb sa c * kL D sb sa c) ≤ 4 * crossings D := by
  have s := h.star (by omega) hm hn hm2 hn2 (by omega) (by omega) xa xb
  rw [sqd_ones (gb_lt sb) fun j hj => ⟨sl_nonneg xb hj, hu j hj⟩, Int.mul_zero] at s
  have v := h.val_two hc hk (by omega) hm2 hn2 ha hb xa xb r1 r2 t0 t1 t2 hu
  have l1 := valL_le (D := D) (sb := sb) (sa := sa) (ord_b h.rb) (ord_a h.ra) a b
  have l2 := valR_le (D := D) (sb := sb) (sa := sa) (ord_b h.rb) (ord_a h.ra) a b
  have z := sz_nonneg (D := D) (sb := sb) (sa := sa)
  have q := k_01 (D := D) (sa := sa) (ord_b h.rb) (ord_a h.ra) c
  exact final_two (k := k) (by omega) q.1 q.2 (n_nonneg c) hM (by omega) v (sumK_le hc) (errs (ord_b h.rb) (ord_a h.ra) h.ga_lt).1 (errs_two h c) ha0

/-- no group is smaller than `a - 1` or `b - 1`: every wrong edge has a nonnegative value -/
theorem NearAny.val_ones (h : NearAny L a b D sb sa) (hL : 1000 ≤ L) (hm2 : 3 * a ≤ m + 2) (hn2 : 3 * b ≤ n + 2) (ha : 100 ≤ a) (hb : 100 ≤ b)
    (xa : excess (ga sa) a = 0) (xb : excess (gb sb) b = 0) (ht : ∀ j, j < 3 → sl (ga sa) a j ≤ 1) (hu : ∀ j, j < 3 → sl (gb sb) b j ≤ 1) {e : Int}
    (he : ∀ u t : Int, (u = 0 ∨ u = 1) → (t = 0 ∨ t = 1) → (∃ j, j < 3 ∧ u = sl (gb sb) b j) → e ≤ a * (1 - u) + b * (1 - t) - 1 + u * t) : e * MM D sb sa ≤ valL a b D sb sa + valR a b D sb sa := by
  have ht' : ∀ j, j < 3 → sl (ga sa) a j = 0 ∨ sl (ga sa) a j = 1 := fun j hj => by have := sl_nonneg xa hj; have := ht j hj; omega
  have hu' : ∀ j, j < 3 → sl (gb sb) b j = 0 ∨ sl (gb sb) b j = 1 := fun j hj => by have := sl_nonneg xb hj; have := hu j hj; omega
  have p : ∀ i j, i < 3 → j < 3 → 0 ≤ sl (gb sb) b i * sl (ga sa) a j := fun i j hi hj => Int.mul_nonneg (sl_nonneg xb hi) (sl_nonneg xa hj)
  have pL : ∀ q p, e * bi (OL (gb sb) (ga sa) (off D sb sa) q p) ≤ bi (OL (gb sb) (ga sa) (off D sb sa) q p) * edgeL a b D sb sa q p := by
    intro q p'
    rw [Int.mul_comm]
    refine bi_mul_le fun r => ?_
    have g := (h.VL_ge (K := 1) (by omega) (by omega) hm2 hn2 (by omega) (by omega) xa xb (ol_iff r)).1
    have j := gb_lt sb q
    have g1 := he _ _ (hu' _ (pl_lt (gb sb q) 1)) (ht' _ (pl_lt (gb sb q) 2)) ⟨_, pl_lt _ _, rfl⟩
    have g2 := p _ _ j (pl_lt (gb sb q) 1)
    unfold cornerL at g; omega
  have pR : ∀ q p, e * bi (OR (gb sb) (ga sa) (off D sb sa) q p) ≤ bi (OR (gb sb) (ga sa) (off D sb sa) q p) * edgeR a b D sb sa q p := by
    intro q p'
    rw [Int.mul_comm]
    refine bi_mul_le fun r => ?_
    have g := (h.VR_ge (K := 1) (by omega) (by omega) hm2 hn2 (by omega) (by omega) xa xb (or_iff r)).1
    have j := gb_lt sb q
    have g1 := he _ _ (hu' _ (pl_lt (gb sb q) 2)) (ht' _ j) ⟨_, pl_lt _ _, rfl⟩
    have g2 := p _ _ j (pl_lt (gb sb q) 1)
    unfold cornerR at g; omega
  have sLs := su_le fun q => su_le fun p => pL q p
  have sRs := su_le fun q => su_le fun p => pR q p
  simp only [su_smul] at sLs sRs
  have e1 : su (eb (OL (gb sb) (ga sa) (off D sb sa))) = su fun q => su fun p => bi (OL (gb sb) (ga sa) (off D sb sa) q p) := rfl
  have e2 : su (eb (OR (gb sb) (ga sa) (off D sb sa))) = su fun q => su fun p => bi (OR (gb sb) (ga sa) (off D sb sa) q p) := rfl
  rw [mm_two, e1, e2, Int.mul_add]
  unfold valL valR
  omega

theorem NearAny.lower_ones (h : NearAny L a b D sb sa) (hL : 1000 ≤ L) (hm : m ≤ 3 * a) (hn : n ≤ 3 * b) (hm2 : 3 * a ≤ m + 2) (hn2 : 3 * b ≤ n + 2) (ha : 100 ≤ a) (hb : 100 ≤ b)
    (xa : excess (ga sa) a = 0) (xb : excess (gb sb) b = 0) (ht : ∀ j, j < 3 → sl (ga sa) a j ≤ 1) (hu : ∀ j, j < 3 → sl (gb sb) b j ≤ 1) {e : Int}
    (he : ∀ u t : Int, (u = 0 ∨ u = 1) → (t = 0 ∨ t = 1) → (∃ j, j < 3 ∧ u = sl (gb sb) b j) → e ≤ a * (1 - u) + b * (1 - t) - 1 + u * t) :
    tri a (3 * a - m) * tri b (3 * b - n) + 4 * (e * MM D sb sa) ≤ 4 * crossings D + 4 * (MM D sb sa * MM D sb sa) + 56 * (MM D sb sa * MM D sb sa * MM D sb sa) := by
  have s := h.star hL hm hn hm2 hn2 ha hb xa xb
  rw [sqd_ones (gb_lt sb) fun j hj => ⟨sl_nonneg xb hj, hu j hj⟩, Int.mul_zero] at s
  have v := h.val_ones hL hm2 hn2 ha hb xa xb ht hu he
  have l1 := valL_le (D := D) (sb := sb) (sa := sa) (ord_b h.rb) (ord_a h.ra) a b
  have l2 := valR_le (D := D) (sb := sb) (sa := sa) (ord_b h.rb) (ord_a h.ra) a b
  have z := sz_nonneg (D := D) (sb := sb) (sa := sa)
  have w := (errs (D := D) (ord_b h.rb) (ord_a h.ra) h.ga_lt).1
  have q := sumK_le' (D := D) (sb := sb) (sa := sa)
  omega

/-- the groups of the first part if `m % 3 = 1` -/
theorem two_or_ones (h : NearAny L a b D sb sa) (xa : excess (ga sa) a = 0) (hd : m + 2 = 3 * a) :
    (∃ c, c < 3 ∧ sl (ga sa) a c = 2 ∧ sl (ga sa) a (pl c 1) = 0 ∧ sl (ga sa) a (pl c 2) = 0) ∨ ∀ j, j < 3 → sl (ga sa) a j ≤ 1 := by
  have s := sl_sum h.ga_lt a
  have h0 := sl_nonneg xa (by decide : 0 < 3)
  have h1 := sl_nonneg xa (by decide : 1 < 3)
  have h2 := sl_nonneg xa (by decide : 2 < 3)
  by_cases g0 : sl (ga sa) a 0 = 2
  · exact Or.inl ⟨0, by decide, g0, (by omega : sl (ga sa) a 1 = 0), (by omega : sl (ga sa) a 2 = 0)⟩
  by_cases g1 : sl (ga sa) a 1 = 2
  · exact Or.inl ⟨1, by decide, g1, (by omega : sl (ga sa) a 2 = 0), (by omega : sl (ga sa) a 0 = 0)⟩
  by_cases g2 : sl (ga sa) a 2 = 2
  · exact Or.inl ⟨2, by decide, g2, (by omega : sl (ga sa) a 0 = 0), (by omega : sl (ga sa) a 1 = 0)⟩
  · refine Or.inr fun j hj => ?_
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> omega

/-- **The lower bound if `m % 3 = 1` and `n % 3 ≠ 1`.** -/
theorem NearAny.gain_one (h : NearAny L a b D sb sa) (hk : 1 ≤ k) (hL : 1000000 * k ≤ L) (hm : m + 2 = 3 * a) (hn : n ≤ 3 * b) (hn2 : 3 * b ≤ n + 1)
    (r1 : (a : Int) ≤ k * (2 * a - b)) (r2 : a ≤ k * b) (ha : 1000000000 * (k * k) ≤ a) (hb : 1000000000 * (k * k) ≤ b)
    {M0 : Int} (hM0 : M0 = 200000 * k) (ha0 : k * (6 * M0 + 28 * (M0 * M0 * M0)) ≤ a) (hb0 : k * (6 * M0 + 28 * (M0 * M0 * M0)) ≤ b)
    (hc : crossings D ≤ (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6)) :
    (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) ≤ crossings D + gain1 m n := by
  have kk1 : k ≤ k * k := Nat.le_mul_of_pos_left k hk
  have ab : b ≤ 2 * a := by
    rcases (by omega : (b : Int) ≤ 2 * a ∨ (2 * a - b : Int) ≤ -1) with r | r
    · omega
    · have := Int.mul_le_mul_of_nonneg_left r (by omega : (0 : Int) ≤ k); omega
  have u := floor_any (m := m) (a := a) (by omega) (by omega) (by omega)
  have v := floor_any (m := n) (a := b) hn (by omega) (by omega)
  have uv := Int.mul_le_mul u v (by omega) (Int.le_trans (by omega) u)
  have e4 : (2 * (((m - 1) * (m - 2) / 6 : Nat) : Int)) * (2 * (((n - 1) * (n - 2) / 6 : Nat) : Int)) = 4 * (((m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) : Nat) : Int) := by rw [Int.natCast_mul]; grind
  rw [e4] at uv
  have hc4 : 4 * (crossings D : Int) ≤ tri a (3 * a - m) * tri b (3 * b - n) := by omega
  have few := h.few (by omega) (by omega) hn (by omega) (by omega) (by omega) (by omega) r2 ab hc4
  rw [← hM0] at few
  have ex := h.no_excess (by omega) (by omega) hn (by omega) (by omega) ha hb r2 ab hk hc4
  have hu : ∀ j, j < 3 → sl (gb sb) b j ≤ 1 := by
    have s := sl_sum (gb_lt sb) b
    have h0 := sl_nonneg ex.2 (by decide : 0 < 3)
    have h1 := sl_nonneg ex.2 (by decide : 1 < 3)
    have h2 := sl_nonneg ex.2 (by decide : 2 < 3)
    intro j hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> omega
  have hu0 : n = 3 * b → ∀ j, j < 3 → sl (gb sb) b j = 0 := by
    intro e
    have s := sl_sum (gb_lt sb) b
    have h0 := sl_nonneg ex.2 (by decide : 0 < 3)
    have h1 := sl_nonneg ex.2 (by decide : 1 < 3)
    have h2 := sl_nonneg ex.2 (by decide : 2 < 3)
    intro j hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> omega
  have dm : m / 3 = a - 1 := by omega
  generalize (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) = U at *
  rcases two_or_ones h ex.1 hm with ⟨c, c3, t0, t1, t2⟩ | ones
  · have key := h.lower_two c3 hk hL (by omega) hn (by omega) (by omega) (by omega) (by omega) ex.1 ex.2 r1 r2 few ha0 t0 t1 t2 hu
    have q := k_01 (D := D) (sa := sa) (ord_b h.rb) (ord_a h.ra) c
    rcases (by omega : n = 3 * b ∨ n + 1 = 3 * b) with e | e
    · have w : W0 a b sb c = a - b - 1 := by unfold W0; rw [hu0 e _ (pl_lt _ _)]; omega
      have dn : n / 3 = b := by omega
      unfold gain1
      rw [ite_eq_right (by omega : ¬ n % 3 = 1), ite_eq_right (by omega : ¬ n % 3 = 2), dm, dn]
      rw [w] at key
      rcases q.1 with q1 | q1 <;> rcases q.2 with q2 | q2 <;> rw [q1, q2] at key <;> omega
    · have w : -(b : Int) + 1 ≤ W0 a b sb c := by
        have := sl_nonneg ex.2 (pl_lt c 2)
        have := hu _ (pl_lt c 2)
        unfold W0
        rcases (by omega : sl (gb sb) b (pl c 2) = 0 ∨ sl (gb sb) b (pl c 2) = 1) with r | r <;> rw [r] <;> omega
      have dn : n / 3 = b - 1 := by omega
      unfold gain1
      rw [ite_eq_right (by omega : ¬ n % 3 = 1), ite_eq_left (by omega : n % 3 = 2), dn]
      rcases q.1 with q1 | q1 <;> rcases q.2 with q2 | q2 <;> rw [q1, q2] at key <;> omega
  · have M1 := mm_nonneg (D := D) (sb := sb) (sa := sa)
    have c1 := cube_le M1 few
    have c2 := Int.mul_le_mul few few M1 (by omega)
    have c0 := mul_self_nonneg M0
    have c3 : 0 ≤ M0 * M0 * M0 := Int.mul_nonneg c0 (by omega)
    have c4 : 6 * M0 + 28 * (M0 * M0 * M0) ≤ k * (6 * M0 + 28 * (M0 * M0 * M0)) := by
      have := Int.mul_le_mul_of_nonneg_right (by omega : (1 : Int) ≤ k) (by omega : 0 ≤ 6 * M0 + 28 * (M0 * M0 * M0)); omega
    have c5 : M0 * M0 ≤ M0 * M0 * M0 := by have := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ M0) c0; omega
    rcases (by omega : n = 3 * b ∨ n + 1 = 3 * b) with e | e
    · have key := h.lower_ones (e := a - 1) (by omega) (by omega) hn (by omega) (by omega) (by omega) (by omega) ex.1 ex.2 ones hu fun u t hu1 ht1 ⟨j, hj, hu2⟩ => by
        rw [hu0 e j hj] at hu2
        subst hu2
        rcases ht1 with r | r <;> subst r <;> omega
      have d1 := Int.mul_le_mul_of_nonneg_left few (mul_self_nonneg (MM D sb sa))
      have d2 := Int.mul_le_mul_of_nonneg_left (show MM D sb sa + 14 * (MM D sb sa * MM D sb sa) ≤ a - 1 by omega) M1
      have : 4 * (MM D sb sa * MM D sb sa) + 56 * (MM D sb sa * MM D sb sa * MM D sb sa) ≤ 4 * (((a : Int) - 1) * MM D sb sa) := by grind
      omega
    · have key := h.lower_ones (e := 0) (by omega) (by omega) hn (by omega) (by omega) (by omega) (by omega) ex.1 ex.2 ones hu fun u t hu1 ht1 _ => by
        rcases hu1 with r | r <;> rcases ht1 with r' | r' <;> subst r r' <;> omega
      have dn : n / 3 = b - 1 := by omega
      unfold gain1
      rw [ite_eq_right (by omega : ¬ n % 3 = 1), ite_eq_left (by omega : n % 3 = 2), dn]
      omega
end
end BookCrossing.Stable
