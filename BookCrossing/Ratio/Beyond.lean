import BookCrossing.Ratio.Stairs
import BookCrossing.Ratio.Threshold
/-!
# The formula is not optimal for large `n`

If `n / m²` is larger than `26 / 27`, `17 / 18` and `40 / 33` for `n ≡ 0, 1, 2 (mod 3)`, then the drawings from `Ratio/Stairs.lean` with a class of `⌊n / 3⌋ - 3` vertices have fewer crossings than all drawings with `i ≤ 2`.
-/
namespace BookCrossing.Ratio
open BookCrossing BookCrossing.Check BookCrossing.Num BookCrossing.Blocks

/-- twice the additional cost of the drawings from `Ratio/Stairs.lean`, whose classes have `y`, `y + j'` and `y + j` vertices -/
def extra (a j j' Q u v : Int) : Int := Q * (3 * (a * a) - a) - (j + j' - 3) * ((a - 1) * (a - 2)) - (j - 4) * (u * (2 * a - u - 3)) - (j' - 4) * (v * (2 * a - v - 3)) + 2 * (u * v + u * (u + 1) + v * (v + 1))
theorem extra_symm (a j j' Q u v : Int) : extra a j j' Q u v = extra a j' j Q v u := by unfold extra; grind
/-- the crossing number is at most that of the drawings from `Ratio/Stairs.lean` -/
theorem stairs_one {a n c y j j' u v k l Q : Nat} (h : u + v + 2 ≤ a) (hn : n = 3 * y + j + j') (k2 : 2 ≤ k) (hk : k ≤ y) (l2 : 2 ≤ l) (hl : l ≤ y)
    (hQ : tri y + tri (y + j') + tri (y + j) = (n - 1) * (n - 2) / 6 + Q) (hc : IsBookCrossingNumber (3 * a + 1) n 3 c) :
    2 * (c : Int) + 2 * ((k + l) * y - a * (k * ((k : Int) - j) + l * ((l : Int) - j')) - k * l + kap j k) ≤ 2 * (((3 * a + 1 - 1) * (3 * a + 1 - 2) / 6 * ((n - 1) * (n - 2) / 6) : Nat) : Int) + extra a j j' Q u v := by
  obtain ⟨x, rfl⟩ : ∃ x, a = u + x + v + 1 + 1 := ⟨a - (u + v + 2), by omega⟩
  obtain ⟨N, N1, N2⟩ := kap_eq j k
  obtain ⟨Z, hZ⟩ := Stairs.exists_drawing (n := n) u x v y (y + j') (y + j) k l N (by omega) (by omega) k2 (by omega) l2 (by omega)
  have hc' : IsBookCrossingNumber (3 * Stairs.D u x v + 4) n 3 c := hc
  have g : (c : Int) ≤ crossings Z := by exact_mod_cast hc'.2 Z
  rw [hZ] at g
  have e1 : (3 * (u + x + v + 1 + 1) + 1 - 1) * (3 * (u + x + v + 1 + 1) + 1 - 2) / 6 = Stairs.cS u x v := by
    rw [tri_thirds _ 1 (by decide) (by omega), tri_shift (u + x + v + 1) 1, tri_one]
    unfold Stairs.cS Stairs.D; omega
  rw [e1]
  have e2 : ((tri y : Int) + (tri (y + j') : Int) + (tri (y + j) : Int)) = (((n - 1) * (n - 2) / 6 : Nat) : Int) + Q := by rw [← Int.natCast_add, ← Int.natCast_add, hQ, Int.natCast_add]
  rw [e2] at g
  rw [N2, Int.natCast_mul]
  generalize (((n - 1) * (n - 2) / 6 : Nat) : Int) = T at *
  have e3 : 2 * (Stairs.cS u x v : Int) = 3 * ((Stairs.D u x v : Int) * Stairs.D u x v) + 5 * Stairs.D u x v + 2 := by
    have := Family.tri_int (Stairs.D u x v)
    unfold Stairs.cS; push_cast; omega
  have t1 := Family.tri_int (Stairs.D u x v)
  have t2 := Family.tri_int u
  have t3 := Family.tri_int v
  have e4 : 2 * (Stairs.pu u x v : Int) = u * (2 * Stairs.D u x v - u - 1) := by unfold Stairs.pu Stairs.D; push_cast; grind
  have e5 : 2 * (Stairs.pv u x v : Int) = v * (2 * Stairs.D u x v - v - 1) := by unfold Stairs.pv Stairs.D; push_cast; grind
  have ed : ((u + x + v + 1 + 1 : Nat) : Int) = Stairs.D u x v + 1 := by unfold Stairs.D; push_cast; omega
  rw [ed]
  clear hc hc' hZ Z e1 e2 hQ hn N1 k2 hk l2 hl h ed
  unfold extra
  push_cast at g
  generalize (Stairs.cS u x v : Int) = cS at *
  generalize (Stairs.pu u x v : Int) = pu at *
  generalize (Stairs.pv u x v : Int) = pv at *
  generalize (tri (Stairs.D u x v) : Int) = td at *
  generalize (Stairs.D u x v : Int) = d at *
  generalize (tri u : Int) = tu at *
  generalize (tri v : Int) = tv at *
  have f1 : 2 * (cS * Q) = (3 * (d * d) + 5 * d + 2) * Q := by rw [← e3, Int.mul_assoc]
  have f2 : 2 * (td * j) = (d * d - d) * j := by rw [← t1, Int.mul_assoc]
  have f3 : 2 * (td * j') = (d * d - d) * j' := by rw [← t1, Int.mul_assoc]
  have f4 : 2 * (pu * j) = u * (2 * d - u - 1) * j := by rw [← e4, Int.mul_assoc]
  have f5 : 2 * (pv * j') = v * (2 * d - v - 1) * j' := by rw [← e5, Int.mul_assoc]
  grind

theorem stairs_le {a n c y j j' u v k l Q : Nat} (h : u + v + 2 ≤ a) (hn : n = 3 * y + j + j') (k2 : 2 ≤ k) (hk : k ≤ y) (l2 : 2 ≤ l) (hl : l ≤ y)
    (hQ : tri y + tri (y + j') + tri (y + j) = (n - 1) * (n - 2) / 6 + Q) (hc : IsBookCrossingNumber (3 * a + 1) n 3 c) :
    2 * (c : Int) + 2 * ((k + l) * y - a * (k * ((k : Int) - j) + l * ((l : Int) - j')) - k * l + (max (kap j k) (kap j' l) : Nat)) ≤
      2 * (((3 * a + 1 - 1) * (3 * a + 1 - 2) / 6 * ((n - 1) * (n - 2) / 6) : Nat) : Int) + extra a j j' Q u v := by
  rcases (by omega : max (kap j k) (kap j' l) = kap j k ∨ max (kap j k) (kap j' l) = kap j' l) with r | r <;> rw [r]
  · exact stairs_one h hn k2 hk l2 hl hQ hc
  · have h2 := stairs_one (Q := Q) (u := v) (v := u) (j := j') (j' := j) (k := l) (l := k) (by omega) (by omega) l2 hl k2 hk (by omega) hc
    rw [extra_symm] at h2
    refine Int.le_trans (Int.le_of_eq ?_) h2
    grind

/-! ### Comparison with the formula -/
theorem kap_drop (k : Nat) : ∀ s e : Nat, kap e k ≤ kap (e + s) k + s * k
  | 0, e => by simp
  | s + 1, e => by
    have h1 := kap_drop k s (e + 1)
    have h2 : kap e k ≤ kap (e + 1) k + k := by
      rcases k with _ | k
      · unfold kap; simp
      · have h3 := (kap_step e k).2
        have h4 : kap (e + 1) (k + 1) = kap e k := by unfold kap; rw [Nat.add_sub_add_right]
        omega
    rw [show e + (s + 1) = e + 1 + s by omega, Nat.succ_mul]; omega
/-- one more edge -/
theorem saving_step {m n a b d i : Nat} (hm : m = 3 * a + 1) (hn : n + d = 3 * b) (hd : d ≤ 2) (i1 : 1 ≤ i) (i2 : i ≤ 2) (hb : 5 ≤ b) (k l : Nat) :
    (saving m n i k l + (b - short d i) + a * gap2 d i ≤ saving m n i (k + 1) l + 2 * (a * k) + a + l ∧ saving m n i (k + 1) l + 2 * (a * k) + a + l ≤ saving m n i k l + (b - short d i) + a * gap2 d i + k) ∧
    (saving m n i k l + (b - short d i) + a * gap1 d i ≤ saving m n i k (l + 1) + 2 * (a * l) + a + k ∧ saving m n i k (l + 1) + 2 * (a * l) + a + k ≤ saving m n i k l + (b - short d i) + a * gap1 d i + l) := by
  have g : 1 ≤ gap2 d i ∧ 1 ≤ gap1 d i := by
    rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2) with rfl | rfl | rfl <;> rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl <;> decide
  rw [saving_table (a := a + 1) (by omega) hn hd i2 hb, saving_table (a := a + 1) (by omega) hn hd i2 hb, saving_table (a := a + 1) (by omega) hn hd i2 hb]
  unfold form
  rw [bonus_kap g.1, bonus_kap g.2, bonus_kap g.1, bonus_kap g.2]
  have s1 := kap_step (gap2 d i) k
  have s2 := kap_step (gap1 d i) l
  have m1 : ((max (kap (gap2 d i) k) (kap (gap1 d i) l) : Nat) : Int) ≤ (max (kap (gap2 d i) (k + 1)) (kap (gap1 d i) l) : Nat) ∧ ((max (kap (gap2 d i) (k + 1)) (kap (gap1 d i) l) : Nat) : Int) ≤ (max (kap (gap2 d i) k) (kap (gap1 d i) l) : Nat) + k := by omega
  have m2 : ((max (kap (gap2 d i) k) (kap (gap1 d i) l) : Nat) : Int) ≤ (max (kap (gap2 d i) k) (kap (gap1 d i) (l + 1)) : Nat) ∧ ((max (kap (gap2 d i) k) (kap (gap1 d i) (l + 1)) : Nat) : Int) ≤ (max (kap (gap2 d i) k) (kap (gap1 d i) l) : Nat) + l := by omega
  generalize ((max (kap (gap2 d i) k) (kap (gap1 d i) l) : Nat) : Int) = M0 at *
  generalize ((max (kap (gap2 d i) (k + 1)) (kap (gap1 d i) l) : Nat) : Int) = M1 at *
  generalize ((max (kap (gap2 d i) k) (kap (gap1 d i) (l + 1)) : Nat) : Int) = M2 at *
  clear s1 s2 g
  push_cast
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> grind
/-- the main comparison; here `b` is at least `r / t + 1 / (t q)` times `a²` -/
theorem beyond_num {a b k l t r q : Int} (q1 : 1 ≤ q) (ha : 3000 * q ≤ a) (t0 : 0 ≤ t ∧ t ≤ 11) (r0 : 0 ≤ r ∧ r ≤ 40) (hB : a * a ≤ q * (t * b - r * (a * a))) (h3 : a * k ≤ b + 5 * a) (h4 : a * l ≤ b + 5 * a) :
    t * (13 * (k + l) + 200 * a) + 3 * (r * (a * a)) < 3 * (t * b) := by
  obtain ⟨B, hB'⟩ : ∃ B, t * b = r * (a * a) + B := ⟨t * b - r * (a * a), by omega⟩
  rw [hB'] at hB ⊢
  have a0 : 0 < a := by omega
  have B0 : 0 ≤ B := by
    refine Int.not_lt.1 fun g => ?_
    have := Int.mul_le_mul_of_nonneg_left (by omega : B ≤ -1) (by omega : 0 ≤ q)
    have := mul_self_nonneg a
    have e : r * (a * a) + B - r * (a * a) = B := by omega
    rw [e] at hB; omega
  have e : r * (a * a) + B - r * (a * a) = B := by omega
  rw [e] at hB
  refine Int.lt_of_mul_lt_mul_left (a := a) ?_ (by omega)
  have k1 := Int.mul_le_mul_of_nonneg_left h3 t0.1
  have k2 := Int.mul_le_mul_of_nonneg_left h4 t0.1
  have k3 := Int.mul_le_mul_of_nonneg_right ha B0
  have k4 := Int.mul_le_mul_of_nonneg_right (by omega : 3000 ≤ a) B0
  have k5 := Int.mul_le_mul_of_nonneg_right r0.2 (mul_self_nonneg a)
  have k6 := Int.mul_le_mul_of_nonneg_right t0.2 (by omega : 0 ≤ a)
  have k7 := Int.mul_le_mul_of_nonneg_right t0.2 (mul_self_nonneg a)
  have k8 := Int.mul_le_mul_of_nonneg_right (by omega : 3000 ≤ a) (by omega : 0 ≤ a)
  have e1 : a * (t * (13 * (k + l) + 200 * a) + 3 * (r * (a * a))) = 13 * (t * (a * k)) + 13 * (t * (a * l)) + 200 * (t * (a * a)) + 3 * (a * (r * (a * a))) := by grind
  have e2 : a * (3 * (r * (a * a) + B)) = 3 * (a * (r * (a * a))) + 3 * (a * B) := by grind
  have e3 : t * (b + 5 * a) = r * (a * a) + B + 5 * (t * a) := by grind
  have e4 : 3000 * q * B = 3000 * (q * B) := Int.mul_assoc _ _ _
  rw [e3] at k1 k2
  rw [e4] at k3
  rw [e1, e2]
  omega

/-! ### The numbers for the three remainders of `n` -/
/-- the number of pairs of vertices in the same class -/
theorem pairs_num {n b d y : Nat} (hn : n + d = 3 * b) (hy : b = y + (if d = 0 then 3 else 4)) (hd : d ≤ 2) (y0 : 1 ≤ y) :
    (d = 0 → n = 3 * y + 5 + 4 ∧ tri y + tri (y + 4) + tri (y + 5) = (n - 1) * (n - 2) / 6 + 7) ∧ (d = 1 → n = 3 * y + 6 + 5 ∧ tri y + tri (y + 5) + tri (y + 6) = (n - 1) * (n - 2) / 6 + 10) ∧
    (d = 2 → n = 3 * y + 5 + 5 ∧ tri y + tri (y + 5) + tri (y + 5) = (n - 1) * (n - 2) / 6 + 8) := by
  have t3 := tri_shift y 3
  have t4 := tri_shift y 4
  have t5 := tri_shift y 5
  have t6 := tri_shift y 6
  rw [show tri 3 = 3 from rfl] at t3
  rw [show tri 4 = 6 from rfl] at t4
  rw [show tri 5 = 10 from rfl] at t5
  rw [show tri 6 = 15 from rfl] at t6
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> subst h <;> simp only [ite_true, reduceCtorEq, ite_false] at hy
  · have T := tri_thirds (y + 3) 0 (by decide) (by omega)
    rw [show 3 * (y + 3) + 0 = n by omega] at T
    exact ⟨by omega, by omega⟩
  · have T := tri_thirds (y + 3) 2 (by decide) (by omega)
    rw [show 3 * (y + 3) + 2 = n by omega] at T
    exact ⟨by omega, by omega⟩
  · have T := tri_thirds (y + 3) 1 (by decide) (by omega)
    rw [show 3 * (y + 3) + 1 = n by omega] at T
    exact ⟨by omega, by omega⟩
/-- the best values of `u` and `v` -/
theorem extra_num {a : Nat} (ha : 1000 ≤ a) : (∃ u v : Nat, u + v + 2 ≤ a ∧ 9 * extra a 5 4 7 u v ≤ 132 * (a * a) + 20 * (9 * a)) ∧ (∃ u v : Nat, u + v + 2 ≤ a ∧ 11 * extra a 6 5 10 u v ≤ 230 * (a * a) + 20 * (11 * a)) ∧
    (∃ u v : Nat, u + v + 2 ≤ a ∧ 6 * extra a 5 5 8 u v ≤ 99 * (a * a) + 20 * (6 * a)) := by
  refine ⟨⟨a / 3, 0, by omega, ?_⟩, ⟨5 * (a / 11), 2 * (a / 11), by omega, ?_⟩, ⟨a / 4, a / 4, by omega, ?_⟩⟩
  · obtain ⟨r, hr, h⟩ : ∃ r, r ≤ 2 ∧ a = 3 * (a / 3) + r := ⟨a % 3, by omega, by omega⟩
    generalize a / 3 = w at *
    subst h
    have rr := Nat.mul_le_mul hr hr
    unfold extra; push_cast; grind
  · obtain ⟨r, hr, h⟩ : ∃ r, r ≤ 10 ∧ a = 11 * (a / 11) + r := ⟨a % 11, by omega, by omega⟩
    generalize a / 11 = w at *
    subst h
    have rr := Nat.mul_le_mul hr hr
    unfold extra; push_cast; grind
  · obtain ⟨r, hr, h⟩ : ∃ r, r ≤ 3 ∧ a = 4 * (a / 4) + r := ⟨a % 4, by omega, by omega⟩
    generalize a / 4 = w at *
    subst h
    have rr := Nat.mul_le_mul hr hr
    unfold extra; push_cast; grind

/-! ### The drawings with a class of `⌊n / 3⌋ - 3` vertices are better -/
theorem beyond_final {a b k l t r s s' e Q E M M' G S : Int} (hs : s + s' = 3 ∨ s + s' = 6) (s0 : 0 ≤ s ∧ s ≤ 3) (s1 : 0 ≤ s' ∧ s' ≤ 3) (he : 0 ≤ e ∧ e ≤ 2) (t0 : 0 < t) (Q0 : 0 ≤ Q) (hk : 0 ≤ k) (hl : 0 ≤ l) (ha : 1 ≤ a)
    (hE : E ≤ (s + s') * r + 2 * (t * Q)) (h1 : b ≤ 2 * (a * k) + l + 3) (h2 : b ≤ 2 * (a * l) + k + 3) (hM : M ≤ M' + 3 * (k + l))
    (hG : G = S - e * (k + l) + (a * k * s + a * l * s') + (M' - M) + Q * (a * a + a - 1)) (main : t * (13 * (k + l) + 200 * a) + 3 * (r * (a * a)) < 3 * (t * b)) (tb : r * (a * a) ≤ t * b) :
    t * (2 * S) + E * (a * a) + 20 * (t * a) < t * (2 * G) := by
  have k1 := Int.mul_le_mul_of_nonneg_right h1 s0.1
  have k2 := Int.mul_le_mul_of_nonneg_right h2 s1.1
  have k3 := Int.mul_le_mul_of_nonneg_right he.2 (by omega : 0 ≤ k + l)
  have k4 := Int.mul_le_mul_of_nonneg_left s0.2 hl
  have k5 := Int.mul_le_mul_of_nonneg_left s1.2 hk
  have k6 := Int.mul_nonneg Q0 (by omega : 0 ≤ a - 1)
  have key : (s + s') * (b - 3) - 13 * (k + l) + 2 * (Q * (a * a)) + 2 * S ≤ 2 * G := by
    have e1 : (2 * (a * k) + l + 3) * s = 2 * (a * k * s) + l * s + 3 * s := by grind
    have e2 : (2 * (a * l) + k + 3) * s' = 2 * (a * l * s') + k * s' + 3 * s' := by grind
    have e3 : Q * (a * a + a - 1) = Q * (a * a) + Q * (a - 1) := by grind
    have e4 : (s + s') * (b - 3) = b * s + b * s' - 3 * s - 3 * s' := by grind
    rw [e1] at k1
    rw [e2] at k2
    rw [e4, hG, e3]
    omega
  have k7 := Int.mul_le_mul_of_nonneg_left key (Int.le_of_lt t0)
  have k8 := Int.mul_le_mul_of_nonneg_right hE (mul_self_nonneg a)
  have k9 := Int.mul_le_mul_of_nonneg_left ha (Int.le_of_lt t0)
  refine Int.lt_of_lt_of_le ?_ k7
  rcases hs with hs | hs <;> rw [hs] at k8 ⊢ <;> grind
theorem beyond_saving {m n a b d i c q k l : Nat} (hm : m = 3 * a + 1) (hn : n + d = 3 * b) (hd : d ≤ 2) (i1 : 1 ≤ i) (i2 : i ≤ 2) (q1 : 1 ≤ q) (ha : 3000 * q ≤ a)
    (hB : (d = 0 → (a : Int) * a ≤ q * (9 * b - 26 * ((a : Int) * a))) ∧ (d = 1 → (a : Int) * a ≤ q * (11 * b - 40 * ((a : Int) * a))) ∧ (d = 2 → (a : Int) * a ≤ q * (6 * b - 17 * ((a : Int) * a))))
    (top : ∀ k' l' : Nat, k' ≤ n → l' ≤ n → saving m n i k' l' ≤ saving m n i k l) (hk : k ≤ n) (hl : l ≤ n) (hc : IsBookCrossingNumber m n 3 c) :
    c + saving m n i k l < (((m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) : Nat) : Int) := by
  subst hm
  -- the numbers
  obtain ⟨t, r, E, J, J', β, Q, u, v, s, s', e, t0, t1, r0, r1, β4, hB', c1, c2, c3, c4, c5, c6, c7, c8, hu, hE, hQ⟩ : ∃ t r E J J' β Q u v s s' e : Nat, 0 < t ∧ t ≤ 11 ∧ 17 ≤ r ∧ r ≤ 40 ∧ β ≤ 4 ∧ (a : Int) * a ≤ q * (t * b - r * ((a : Int) * a)) ∧
      J = gap2 d i + s ∧ J' = gap1 d i + s' ∧ β = short d i + e ∧ (s + s' = 3 ∨ s + s' = 6) ∧ s ≤ 3 ∧ s' ≤ 3 ∧ e ≤ 2 ∧ E ≤ (s + s') * r + 2 * (t * more d i) ∧ u + v + 2 ≤ a ∧ t * extra a J J' Q u v ≤ E * ((a : Int) * a) + 20 * (t * a) ∧
      ∀ y, b = y + β → 1 ≤ y → n = 3 * y + J + J' ∧ tri y + tri (y + J') + tri (y + J) = (n - 1) * (n - 2) / 6 + Q := by
    obtain ⟨⟨u0, v0, x0, x0'⟩, ⟨u1, v1, x1, x1'⟩, u2, v2, x2, x2'⟩ := extra_num (a := a) (by omega)
    have P := fun y h h' => pairs_num (y := y) hn h hd h'
    rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2) with rfl | rfl | rfl <;> simp only [ite_true, reduceCtorEq, ite_false] at P
    · have g : ∃ s s' e : Nat, 5 = gap2 0 i + s ∧ 4 = gap1 0 i + s' ∧ 3 = short 0 i + e ∧ (s + s' = 3 ∨ s + s' = 6) ∧ s ≤ 3 ∧ s' ≤ 3 ∧ e ≤ 2 ∧ 132 ≤ (s + s') * 26 + 2 * (9 * more 0 i) := by
        rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl
        · exact ⟨3, 3, 2, by decide⟩
        · exact ⟨2, 1, 1, by decide⟩
      obtain ⟨s, s', e, g1, g2, g3, g4, g5, g6, g7, g8⟩ := g
      exact ⟨9, 26, 132, 5, 4, 3, 7, u0, v0, s, s', e, by decide, by decide, by decide, by decide, by decide, hB.1 rfl, g1, g2, g3, g4, g5, g6, g7, g8, x0, x0', fun y h h' => (P y h h').1 trivial⟩
    · have g : ∃ s s' e : Nat, 6 = gap2 1 i + s ∧ 5 = gap1 1 i + s' ∧ 4 = short 1 i + e ∧ (s + s' = 3 ∨ s + s' = 6) ∧ s ≤ 3 ∧ s' ≤ 3 ∧ e ≤ 2 ∧ 230 ≤ (s + s') * 40 + 2 * (11 * more 1 i) := by
        rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl
        · exact ⟨3, 3, 2, by decide⟩
        · exact ⟨2, 1, 1, by decide⟩
      obtain ⟨s, s', e, g1, g2, g3, g4, g5, g6, g7, g8⟩ := g
      exact ⟨11, 40, 230, 6, 5, 4, 10, u1, v1, s, s', e, by decide, by decide, by decide, by decide, by decide, hB.2.1 rfl, g1, g2, g3, g4, g5, g6, g7, g8, x1, x1', fun y h h' => (P y h h').2.1 trivial⟩
    · have g : ∃ s s' e : Nat, 5 = gap2 2 i + s ∧ 5 = gap1 2 i + s' ∧ 4 = short 2 i + e ∧ (s + s' = 3 ∨ s + s' = 6) ∧ s ≤ 3 ∧ s' ≤ 3 ∧ e ≤ 2 ∧ 99 ≤ (s + s') * 17 + 2 * (6 * more 2 i) := by
        rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl
        · exact ⟨3, 3, 2, by decide⟩
        · exact ⟨1, 2, 1, by decide⟩
      obtain ⟨s, s', e, g1, g2, g3, g4, g5, g6, g7, g8⟩ := g
      exact ⟨6, 17, 99, 5, 5, 4, 8, u2, v2, s, s', e, by decide, by decide, by decide, by decide, by decide, hB.2.2 rfl, g1, g2, g3, g4, g5, g6, g7, g8, x2, x2', fun y h h' => (P y h h').2.2 trivial⟩
  have aa := mul_self_nonneg (a : Int)
  have B0 : 0 ≤ (t : Int) * b - r * ((a : Int) * a) := by
    refine Int.not_lt.1 fun g => ?_
    have := Int.mul_le_mul_of_nonneg_left (by omega : (t : Int) * b - r * ((a : Int) * a) ≤ -1) (by omega : (0 : Int) ≤ q)
    omega
  obtain ⟨T2, T1, T3⟩ := table_le hd i2
  have g0 : 1 ≤ gap2 d i ∧ 1 ≤ gap1 d i := by
    rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2) with rfl | rfl | rfl <;> rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl <;> decide
  -- `b` is large
  have b1 := Int.mul_le_mul_of_nonneg_right (by omega : (17 : Int) ≤ r) aa
  have b2 := Int.mul_le_mul_of_nonneg_right (by omega : (t : Int) ≤ 11) (by omega : (0 : Int) ≤ b)
  have b3 := Int.mul_le_mul_of_nonneg_right (by omega : (3000 : Int) ≤ a) (by omega : (0 : Int) ≤ a)
  have b4 := Int.mul_le_mul_of_nonneg_right (by omega : (3000 : Int) ≤ a) (by omega : (0 : Int) ≤ b)
  have hb : 4000 * (a : Int) ≤ b := by omega
  -- the sizes of `k` and `l`
  have G2 : (a : Int) ≤ a * gap2 d i ∧ (a : Int) * gap2 d i ≤ 4 * a := by
    have h1 := Int.mul_le_mul_of_nonneg_left (by omega : (1 : Int) ≤ gap2 d i) (by omega : (0 : Int) ≤ a)
    have h2 := Int.mul_le_mul_of_nonneg_left (by omega : (gap2 d i : Int) ≤ 4) (by omega : (0 : Int) ≤ a)
    omega
  have G1 : (a : Int) ≤ a * gap1 d i ∧ (a : Int) * gap1 d i ≤ 4 * a := by
    have h1 := Int.mul_le_mul_of_nonneg_left (by omega : (1 : Int) ≤ gap1 d i) (by omega : (0 : Int) ≤ a)
    have h2 := Int.mul_le_mul_of_nonneg_left (by omega : (gap1 d i : Int) ≤ 4) (by omega : (0 : Int) ≤ a)
    omega
  have kk : ∀ x : Nat, 3000 * (x : Int) ≤ a * x := fun x => Int.mul_le_mul_of_nonneg_right (by omega : (3000 : Int) ≤ a) (by omega : (0 : Int) ≤ x)
  have step := saving_step (m := 3 * a + 1) (a := a) (i := i) rfl hn hd i1 i2 (by omega)
  have h3 : (a : Int) * k ≤ b + 5 * a := by
    rcases k with _ | x
    · simp; omega
    · have h := (step x l).1.2
      have h' := top x l (by omega) hl
      have := kk x
      have e1 : (a : Int) * ((x + 1 : Nat) : Int) = a * x + a := by push_cast; rw [Int.mul_add, Int.mul_one]
      rw [e1]; omega
  have h4 : (a : Int) * l ≤ b + 5 * a := by
    rcases l with _ | x
    · simp; omega
    · have h := (step k x).2.2
      have h' := top k x hk (by omega)
      have := kk x
      have e1 : (a : Int) * ((x + 1 : Nat) : Int) = a * x + a := by push_cast; rw [Int.mul_add, Int.mul_one]
      rw [e1]; omega
  have K := kk k
  have L := kk l
  have h1 : (b : Int) ≤ 2 * (a * k) + l + 3 := by
    have h := (step k l).1.1
    have h' := top (k + 1) l (by omega) hl
    omega
  have h2 : (b : Int) ≤ 2 * (a * l) + k + 3 := by
    have h := (step k l).2.1
    have h' := top k (l + 1) hk (by omega)
    omega
  have two : ∀ x : Nat, x ≤ 1 → (a : Int) * x ≤ a := fun x h => by have := Int.mul_le_mul_of_nonneg_left (by omega : (x : Int) ≤ 1) (by omega : (0 : Int) ≤ a); omega
  have k2 : 2 ≤ k := Nat.not_lt.1 fun g => by have := two k (by omega); omega
  have l2 : 2 ≤ l := Nat.not_lt.1 fun g => by have := two l (by omega); omega
  -- the drawing
  obtain ⟨y, hy⟩ : ∃ y, b = y + β := ⟨b - β, by omega⟩
  obtain ⟨n1, n2⟩ := hQ y hy (by omega)
  have W := stairs_le hu n1 k2 (by omega) l2 (by omega) n2 hc
  have W' := Int.mul_le_mul_of_nonneg_left W (by omega : (0 : Int) ≤ t)
  have main := beyond_num (by omega) (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hB' h3 h4
  rw [saving_table (a := a + 1) (by omega) hn hd i2 (by omega)]
  have hM : ((max (bonus (gap2 d i) k) (bonus (gap1 d i) l) : Nat) : Int) ≤ (max (kap J k) (kap J' l) : Nat) + 3 * (k + l) := by
    rw [bonus_kap g0.1, bonus_kap g0.2]
    have p1 := kap_drop k s (gap2 d i)
    have p2 := kap_drop l s' (gap1 d i)
    have p3 := Nat.mul_le_mul_right k c5
    have p4 := Nat.mul_le_mul_right l c6
    rw [← c1] at p1
    rw [← c2] at p2
    omega
  have res := beyond_final (a := a) (b := b) (k := k) (l := l) (t := t) (r := r) (s := s) (s' := s') (e := e) (Q := more d i) (E := E) (G := (k + l) * y - a * (k * ((k : Int) - J) + l * ((l : Int) - J')) - k * l + (max (kap J k) (kap J' l) : Nat))
    (S := form (a + 1) b (gap2 d i) (gap1 d i) (more d i) (short d i) k l) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by exact_mod_cast c8) h1 h2 hM ?_ main (by omega)
  · refine Int.lt_of_mul_lt_mul_left (a := 2 * t) ?_ (by omega)
    generalize form (a + 1) b (gap2 d i) (gap1 d i) (more d i) (short d i) k l = S at *
    clear hM main step kk top hQ hB hB'
    grind
  · clear hM main step kk top hQ hB hB' W W' hc
    have ey : (y : Int) = b - short d i - e := by omega
    rw [ey, c1, c2]
    unfold form
    generalize ((max (bonus (gap2 d i) k) (bonus (gap1 d i) l) : Nat) : Int) = M
    generalize ((max (kap (gap2 d i + s) k) (kap (gap1 d i + s') l) : Nat) : Int) = M'
    push_cast
    grind
end BookCrossing.Ratio
