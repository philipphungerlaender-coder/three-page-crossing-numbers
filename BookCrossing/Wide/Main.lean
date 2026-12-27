import BookCrossing.Optimal.Exists
import BookCrossing.Wide.Value
/-!
# A lower bound with the best constant if `n` is much larger than `m`

`lower_bound_wide`: For every `T ≥ 1` there are `N` and `K` such that for all `m ≥ N` and `n ≥ K m`, no drawing has fewer than `U - (1/6 + 1/(6 T)) n² / m` crossings, where `U` is the number of crossings of the construction.
For `m = 3 a - 2`, the constant `1/6` is the best possible one.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

/-! ## The numbers -/
/-- the errors for all wrong edges -/
theorem wide_err {a s' y M sq AY : Int} (ha : 1000 ≤ a) (hy : 0 ≤ y) (h1 : 2 * (a * y * (a * y)) ≤ 9 * AY) (h2 : sq ≤ 2 * (3 * ((y + 2) * (y + 2)))) :
    EW a s' y * M + sq - AY ≤ 294 * (M * M) + 48 + 4 * (a * M) + 12 * M + 4 * (s' * M) := by
  have q1 := mul_self_nonneg (a * y - 72 * M)
  have q2 := mul_self_nonneg (y - M)
  have q3 := mul_self_nonneg (y - 2)
  have q4 : 1000000 * (y * y) ≤ a * y * (a * y) := by
    have k := Int.mul_le_mul_of_nonneg_right ha hy
    have k0 := Int.mul_le_mul k k (by omega) (by omega)
    grind
  have q5 := mul_self_nonneg y
  unfold EW
  generalize e : a * y = u at *
  have t : a * (2 * y + 1) = 2 * u + a := by grind
  rw [t]
  grind
/-- the saving of `k` and `l` edges -/
theorem wide_par (b g k l : Int) : g * (4 * (b * (k + l)) - 2 * (g * (k * k - k + (l * l - l)))) ≤ (2 * b + g) * (2 * b + g) := by
  have q1 := mul_self_nonneg (2 * g * k - (2 * b + g))
  have q2 := mul_self_nonneg (2 * g * l - (2 * b + g))
  grind
/-- the small terms; `Q` is a large number, `r = 1200000000 Q` -/
theorem wide_small {a b g M OA s' Q r : Int} (hQ : 1 ≤ Q) (hr : r = 1200000000 * Q) (ha : r * (2 * r + 1) ≤ a) (hb : 40000 * (Q * a) ≤ b) (hs : 40000 * (Q * s') ≤ b) (hs0 : 0 ≤ s') (hg : 0 ≤ g ∧ g ≤ 2 * a)
    (hM : 0 ≤ M) (hM1 : a * M ≤ 5000 * b) (hO : r * OA ≤ 12 * (a * (M * M)) + 12 * (r * (M * M) * (2 * r + 1))) :
    Q * (g * (298 * (M * M) + 48 + OA + 4 * (a * M) + 12 * M + 4 * (s' * M))) ≤ 6 * (b * b) := by
  have r0 : 1200000000 ≤ r := by omega
  have r1 : r ≤ r * (2 * r + 1) := by
    have := Int.mul_nonneg (by omega : 0 ≤ r) (by omega : 0 ≤ 2 * r); grind
  have a0 : 0 ≤ a := by omega
  have aQ : a ≤ Q * a := by have := Int.mul_le_mul_of_nonneg_right hQ a0; omega
  have b0 : 0 ≤ b := by omega
  have MM := mul_self_nonneg M
  have W0 := Int.mul_nonneg a0 MM
  -- the square of the number of edges
  have aM0 := Int.mul_nonneg a0 hM
  have w1 : a * (a * (M * M)) ≤ 25000000 * (b * b) := by
    have := Int.mul_le_mul hM1 hM1 aM0 (by omega)
    grind
  have w2 : r * (2 * r + 1) * (a * (M * M)) ≤ 25000000 * (b * b) := Int.le_trans (Int.mul_le_mul_of_nonneg_right ha W0) w1
  have w3 : r * (a * (M * M)) ≤ 25000000 * (b * b) := Int.le_trans (Int.mul_le_mul_of_nonneg_right r1 W0) w2
  have B0 := mul_self_nonneg b
  -- the six terms
  have t1 : Q * (g * (298 * (M * M))) ≤ b * b := by
    have k := Int.mul_le_mul_of_nonneg_right hg.2 MM
    have k1 := Int.mul_le_mul_of_nonneg_left k (by omega : 0 ≤ 298 * Q)
    have k2 : 298 * Q * (2 * a * (M * M)) = 596 * (Q * (a * (M * M))) := by grind
    have k3 : r * (a * (M * M)) = 1200000000 * (Q * (a * (M * M))) := by rw [hr, Int.mul_assoc]
    have k4 : 298 * Q * (g * (M * M)) = Q * (g * (298 * (M * M))) := by grind
    have k5 : r * (2 * r + 1) * (a * (M * M)) = 2 * (r * (r * (a * (M * M)))) + r * (a * (M * M)) := by grind
    have k6 : 1200000000 * (r * (a * (M * M))) ≤ r * (r * (a * (M * M))) := Int.mul_le_mul_of_nonneg_right r0 (Int.mul_nonneg (by omega) W0)
    omega
  have bb : b ≤ b * b := by
    have := Int.mul_le_mul_of_nonneg_right (by omega : 1 ≤ b) b0; omega
  have t2 : Q * (g * 48) ≤ b * b := by
    have k := Int.mul_le_mul_of_nonneg_left hg.2 (by omega : 0 ≤ Q)
    have k1 : Q * (2 * a) = 2 * (Q * a) := by grind
    have k2 : Q * (g * 48) = 48 * (Q * g) := by grind
    omega
  have t3 : Q * (g * OA) ≤ b * b := by
    have k := Int.mul_le_mul_of_nonneg_left hO hg.1
    have k0 : 0 ≤ 12 * (a * (M * M)) + 12 * (r * (M * M) * (2 * r + 1)) := by
      have := Int.mul_nonneg (Int.mul_nonneg (by omega : 0 ≤ r) MM) (by omega : 0 ≤ 2 * r + 1); omega
    have k1 := Int.mul_le_mul_of_nonneg_right hg.2 k0
    have k2 : 2 * a * (12 * (a * (M * M)) + 12 * (r * (M * M) * (2 * r + 1))) = 24 * (a * (a * (M * M))) + 24 * (r * (2 * r + 1) * (a * (M * M))) := by grind
    have k3 : g * (r * OA) = 1200000000 * (Q * (g * OA)) := by rw [hr]; grind
    omega
  have ab : 40000 * (Q * a) * b ≤ b * b := Int.mul_le_mul_of_nonneg_right hb b0
  have t4 : Q * (g * (4 * (a * M))) ≤ b * b := by
    have k := Int.mul_le_mul_of_nonneg_left hM1 a0
    have k1 := Int.mul_le_mul_of_nonneg_right hg.2 aM0
    have k2 := Int.mul_le_mul_of_nonneg_left (Int.le_trans k1 (by grind : 2 * a * (a * M) ≤ 10000 * (a * b))) (by omega : 0 ≤ 4 * Q)
    grind
  have t5 : Q * (g * (12 * M)) ≤ b * b := by
    have k1 := Int.mul_le_mul_of_nonneg_right hg.2 hM
    have k2 := Int.mul_le_mul_of_nonneg_left (Int.le_trans k1 (by grind : 2 * a * M ≤ 10000 * b)) (by omega : 0 ≤ 12 * Q)
    have k3 := Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_right (by omega : 3 ≤ a) b0) (by omega : 0 ≤ 40000 * Q)
    grind
  have t6 : Q * (g * (4 * (s' * M))) ≤ b * b := by
    have k1 := Int.mul_le_mul_of_nonneg_right hg.2 hM
    have k2 := Int.mul_le_mul_of_nonneg_left (Int.le_trans k1 (by grind : 2 * a * M ≤ 10000 * b)) (Int.mul_nonneg (by omega : 0 ≤ 4 * Q) hs0)
    have k3 := Int.mul_le_mul_of_nonneg_right hs b0
    grind
  have e : Q * (g * (298 * (M * M) + 48 + OA + 4 * (a * M) + 12 * M + 4 * (s' * M))) =
      Q * (g * (298 * (M * M))) + Q * (g * 48) + Q * (g * OA) + Q * (g * (4 * (a * M))) + Q * (g * (12 * M)) + Q * (g * (4 * (s' * M))) := by grind
  omega
/-- the result as a statement about `m`, `n` and the number of crossings -/
theorem wide_final {a b m n g s T z Z : Int} (hT : 1 ≤ T) (hg : g = 2 * a - 1 - s) (hs0 : 0 ≤ s) (hs : 100 * T * (1 + s) ≤ a) (ha : 1 ≤ a) (hb : 40000 * (100 * T * a) ≤ b)
    (h : 100 * T * (g * Z) ≤ 100 * T * ((2 * b + g) * (2 * b + g)) + 6 * (b * b)) (hz : 4 * z ≤ Z) (hm : 0 ≤ m ∧ m ≤ 3 * a) (hn : 3 * b ≤ n + 2) (hn0 : 100 * T ≤ n) :
    6 * T * m * z ≤ (T + 1) * (n * n) := by
  have n0 := mul_self_nonneg n
  rcases (by omega : z ≤ 0 ∨ 1 ≤ z) with e | e
  · have k1 := Int.mul_nonneg (Int.mul_nonneg (by omega : 0 ≤ 6 * T) hm.1) (by omega : 0 ≤ -z)
    have k2 := Int.mul_nonneg (by omega : 0 ≤ T + 1) n0
    rw [Int.mul_neg] at k1
    omega
  have sT : 1 + s ≤ 100 * T * (1 + s) := by
    have := Int.mul_nonneg (by omega : 0 ≤ 100 * T - 1) (by omega : 0 ≤ 1 + s); grind
  have aT : a ≤ 100 * T * a := by
    have := Int.mul_nonneg (by omega : 0 ≤ 100 * T - 1) (by omega : 0 ≤ a); grind
  have g0 : 0 ≤ g := by omega
  have b0 : 0 ≤ b := by omega
  -- the main term
  have t1 : 100 * T * ((2 * b + g) * (2 * b + g)) ≤ 400 * T * (b * b) + b * b := by
    have k := Int.mul_le_mul (by omega : 2 * b + g ≤ 2 * b + 2 * a) (by omega : 2 * b + g ≤ 2 * b + 2 * a) (by omega) (by omega)
    have k1 := Int.mul_le_mul_of_nonneg_left k (by omega : 0 ≤ 100 * T)
    have k2 := Int.mul_le_mul_of_nonneg_right hb b0
    have k3 := Int.mul_le_mul_of_nonneg_left (by omega : a ≤ b) (Int.mul_nonneg (by omega : 0 ≤ 100 * T) (by omega : 0 ≤ a))
    have k4 := mul_self_nonneg b
    grind
  have t2 : (200 * T - 1) * a ≤ 100 * T * g := by rw [hg]; grind
  have t3 : (200 * T - 1) * a * (4 * z) ≤ (400 * T + 7) * (b * b) := by
    have k1 := Int.mul_le_mul t2 hz (by omega) (Int.mul_nonneg (by omega) g0)
    grind
  have t4 : (200 * T - 1) * (12 * (m * z)) ≤ (400 * T + 7) * ((n + 2) * (n + 2)) := by
    have k1 := Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_right hm.2 (by omega : 0 ≤ z)) (by omega : 0 ≤ 12 * (200 * T - 1))
    have k2 := Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul hn hn (by omega) (by omega)) (by omega : 0 ≤ 400 * T + 7)
    grind
  have t5 : T * ((400 * T + 7) * ((n + 2) * (n + 2))) ≤ (400 * T - 2) * ((T + 1) * (n * n)) := by
    have k1 := Int.mul_le_mul_of_nonneg_right hn0 (by omega : 0 ≤ n)
    have k2 := Int.mul_le_mul_of_nonneg_left k1 (by omega : 0 ≤ 21 * T)
    have k3 := Int.mul_le_mul_of_nonneg_right hT n0
    have k4 : (n + 2) * (n + 2) ≤ n * n + 5 * n := by grind
    have k5 := Int.mul_le_mul_of_nonneg_left k4 (Int.mul_nonneg (by omega : 0 ≤ T) (by omega : 0 ≤ 400 * T + 7))
    have k6 := Int.mul_le_mul_of_nonneg_left hT (Int.mul_nonneg (by omega : 0 ≤ T) (by omega : 0 ≤ n))
    grind
  have t6 : (400 * T - 2) * (6 * T * m * z) ≤ (400 * T - 2) * ((T + 1) * (n * n)) := by
    have k1 := Int.mul_le_mul_of_nonneg_left t4 (by omega : 0 ≤ T)
    grind
  exact Int.le_of_mul_le_mul_left t6 (by omega)

/-! ## Drawings close to the construction -/
section
variable {m n L a b : Nat} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat}
/-- the losses in the first part are small -/
theorem Close.oa_le (h : Close L a b D sb sa) (hm : m ≤ 3 * a) {r : Int} (hr : 1 ≤ r) :
    r * OA b D sb sa ≤ 12 * (a * (MM D sb sa * MM D sb sa)) + 12 * (r * (MM D sb sa * MM D sb sa) * (2 * r + 1)) := by
  have oa := ord_a (D := D) h.ra
  have cM := ct_types (D := D) (sb := sb) (sa := sa)
  have cL := ct_nonneg (OL (gb sb) (ga sa) (off D sb sa))
  have cR := ct_nonneg (OR (gb sb) (ga sa) (off D sb sa))
  have eL : su (ea (OL (gb sb) (ga sa) (off D sb sa))) = ct (OL (gb sb) (ga sa) (off D sb sa)) := (su_comm fun q p => bi (OL (gb sb) (ga sa) (off D sb sa) q p)).symm
  have eR : su (ea (OR (gb sb) (ga sa) (off D sb sa))) = ct (OR (gb sb) (ga sa) (off D sb sa)) := (su_comm fun q p => bi (OR (gb sb) (ga sa) (off D sb sa) q p)).symm
  have k1 := over_sharp (Y := fun t => pos (sig (gb sb) (ga sa) (off D sb sa) t - pos (-dev (gb sb) b (pl (ga sa t) 2)))) oa h.ga_lt (ea_nonneg (OL (gb sb) (ga sa) (off D sb sa))) (fun _ => pos_nonneg _) (C := MM D sb sa) (by omega) hr
  have k2 := over_sharp (Y := fun t => pos (mu (gb sb) (ga sa) (off D sb sa) t - pos (-dev (gb sb) b (pl (ga sa t) 2)))) oa.rev h.ga_lt (ea_nonneg (OR (gb sb) (ga sa) (off D sb sa))) (fun _ => pos_nonneg _) (C := MM D sb sa) (by omega) hr
  have k3 := Int.mul_le_mul_of_nonneg_left (by omega : (m : Int) ≤ 3 * a) (mul_self_nonneg (MM D sb sa))
  unfold OA
  rw [Int.mul_add]
  generalize MM D sb sa = M at *
  grind
/-- **The number of crossings of a drawing close to the construction**, up to small terms, with the cost `JV` of the pairs in the wrong order -/
theorem Close.wide_swap (h : Close L a b D sb sa) {Q : Nat} (hQ : 1 ≤ Q) (hL : 320000 * Q + 1000000 ≤ L) (hm : m ≤ 3 * a) (hm2 : 3 * a ≤ m + 2) (hn : n ≤ 3 * b) (hn2 : 3 * b ≤ n + 2)
    (ha : 1200000000 * (Q : Int) * (2 * (1200000000 * Q) + 1) ≤ a) (hb : 40000 * ((Q : Int) * a) ≤ b) (hX : excess (ga sa) a = 0)
    (hc : 4 * (crossings D : Int) ≤ tri a (3 * a - m) * tri b (3 * b - n)) :
    ∃ s : Int, 0 ≤ s ∧ Q * (1 + s) ≤ a ∧ Q * ((2 * a - 1 - s) * (tri a (3 * a - m) * tri b (3 * b - n) + JV D sb sa - 4 * crossings D)) ≤
      Q * ((2 * b + (2 * a - 1 - s)) * (2 * b + (2 * a - 1 - s))) + 6 * ((b : Int) * b) := by
  have a1 : 1200000000 * (Q : Int) ≤ a := by
    have := Int.mul_nonneg (by omega : 0 ≤ 1200000000 * (Q : Int)) (by omega : 0 ≤ 2 * (1200000000 * (Q : Int))); grind
  have aQ : (a : Int) ≤ Q * a := by have := Int.mul_le_mul_of_nonneg_right (by omega : (1 : Int) ≤ Q) (by omega : 0 ≤ (a : Int)); omega
  -- the numbers `s` and `s'`
  obtain ⟨s, s0, s1, s2⟩ : ∃ s : Int, 0 ≤ s ∧ 4 * (a : Int) ≤ s * L ∧ 2 * ((Q : Int) * (1 + s)) ≤ a := by
    refine ⟨4 * (a : Int) / L + 1, ?_, ?_, ?_⟩
    · have := Int.ediv_nonneg (by omega : 0 ≤ 4 * (a : Int)) (by omega : 0 ≤ (L : Int)); omega
    · have k1 := Int.mul_ediv_add_emod (4 * (a : Int)) L
      have k2 := Int.emod_lt_of_pos (4 * (a : Int)) (by omega : 0 < (L : Int))
      have k3 : (4 * (a : Int) / L + 1) * L = L * (4 * (a : Int) / L) + L := by grind
      omega
    · have k1 := Int.mul_ediv_add_emod (4 * (a : Int)) L
      have k2 := Int.emod_nonneg (4 * (a : Int)) (by omega : (L : Int) ≠ 0)
      refine Int.le_of_mul_le_mul_left (a := L) ?_ (by omega)
      have k3 : (L : Int) * (2 * (Q * (1 + (4 * (a : Int) / L + 1)))) = 2 * (Q * (L * (4 * (a : Int) / L))) + 4 * (Q * L) := by grind
      have k4 := Int.mul_le_mul_of_nonneg_left (by omega : (L : Int) * (4 * (a : Int) / L) ≤ 4 * a) (by omega : 0 ≤ (Q : Int))
      have k5 := Int.mul_le_mul_of_nonneg_right (by omega : 16 * (Q : Int) ≤ L) (by omega : 0 ≤ (a : Int))
      have k6 := Int.mul_le_mul_of_nonneg_left (by omega : 8 * (Q : Int) ≤ a) (by omega : 0 ≤ (L : Int))
      rw [k3]; grind
  obtain ⟨s', s0', s1', s2'⟩ : ∃ s' : Int, 0 ≤ s' ∧ 4 * (b : Int) ≤ s' * L ∧ 40000 * ((Q : Int) * s') ≤ b := by
    refine ⟨4 * (b : Int) / L + 1, ?_, ?_, ?_⟩
    · have := Int.ediv_nonneg (by omega : 0 ≤ 4 * (b : Int)) (by omega : 0 ≤ (L : Int)); omega
    · have k1 := Int.mul_ediv_add_emod (4 * (b : Int)) L
      have k2 := Int.emod_lt_of_pos (4 * (b : Int)) (by omega : 0 < (L : Int))
      have k3 : (4 * (b : Int) / L + 1) * L = L * (4 * (b : Int) / L) + L := by grind
      omega
    · have k1 := Int.mul_ediv_add_emod (4 * (b : Int)) L
      have k2 := Int.emod_nonneg (4 * (b : Int)) (by omega : (L : Int) ≠ 0)
      refine Int.le_of_mul_le_mul_left (a := L) ?_ (by omega)
      have k3 : (L : Int) * (40000 * (Q * (4 * (b : Int) / L + 1))) = 40000 * (Q * (L * (4 * (b : Int) / L))) + 40000 * (Q * L) := by grind
      have k4 := Int.mul_le_mul_of_nonneg_left (by omega : (L : Int) * (4 * (b : Int) / L) ≤ 4 * b) (by omega : 0 ≤ (Q : Int))
      have k5 := Int.mul_le_mul_of_nonneg_right (by omega : 320000 * (Q : Int) ≤ L) (by omega : 0 ≤ (b : Int))
      have k6 := Int.mul_le_mul_of_nonneg_left (by omega : 80000 * (Q : Int) ≤ b) (by omega : 0 ≤ (L : Int))
      rw [k3]; grind
  have sQ : 1 + s ≤ Q * (1 + s) := by have := Int.mul_le_mul_of_nonneg_right (by omega : (1 : Int) ≤ Q) (by omega : 0 ≤ 1 + s); omega
  have sQ' : s' ≤ Q * s' := by have := Int.mul_le_mul_of_nonneg_right (by omega : (1 : Int) ≤ Q) s0'; omega
  refine ⟨s, s0, by omega, ?_⟩
  have y := h.up_b (by omega)
  have cM := ct_types (D := D) (sb := sb) (sa := sa)
  have cL := ct_nonneg (OL (gb sb) (ga sa) (off D sb sa))
  have cR := ct_nonneg (OR (gb sb) (ga sa) (off D sb sa))
  have cnt := h.wide_count (by omega) hm hm2 hn hn2 (by omega) (by omega) hX hc
  obtain ⟨k, l, v⟩ := h.wide_sum (by omega) hm2 hn hn2 (by omega) (by omega) hX s1 s1' (by omega) (by omega) s0'
  have t := h.total_sharp
  have sq := h.sq_wide hm2 hn hn2 hX
  have dx := dx_le (D := D) (sb := sb) (sa := sa)
  have ay : 2 * ((a : Int) * excess (gb sb) b * (a * excess (gb sb) b)) ≤ 9 * AY b D sb sa := h.large_b (by omega) (by omega)
  have er := wide_err (M := MM D sb sa) (s' := s') (by omega : 1000 ≤ (a : Int)) y.1 ay sq
  have oa := h.oa_le hm (r := 1200000000 * Q) (by omega)
  have g0 : 0 ≤ 2 * (a : Int) - 1 - s := by omega
  have sm := wide_small (by omega : 1 ≤ (Q : Int)) rfl ha hb s2' s0' ⟨g0, by omega⟩ (by omega : 0 ≤ MM D sb sa) cnt oa
  have pr := wide_par b (2 * a - 1 - s) k l
  generalize (2 * (a : Int) - 1 - s) = g at *
  have fin : tri a (3 * a - m) * tri b (3 * b - n) + JV D sb sa - 4 * crossings D ≤ (4 * (b * (k + l)) - 2 * (g * (k * k - k + (l * l - l)))) +
      (298 * (MM D sb sa * MM D sb sa) + 48 + OA b D sb sa + 4 * (a * MM D sb sa) + 12 * MM D sb sa + 4 * (s' * MM D sb sa)) := by omega
  have k1 := Int.mul_le_mul_of_nonneg_left fin g0
  rw [Int.mul_add] at k1
  have k2 := Int.mul_le_mul_of_nonneg_left (Int.le_trans k1 (Int.add_le_add_right pr _)) (by omega : 0 ≤ (Q : Int))
  rw [Int.mul_add] at k2
  omega
/-- the same without this cost -/
theorem Close.wide_le (h : Close L a b D sb sa) {Q : Nat} (hQ : 1 ≤ Q) (hL : 320000 * Q + 1000000 ≤ L) (hm : m ≤ 3 * a) (hm2 : 3 * a ≤ m + 2) (hn : n ≤ 3 * b) (hn2 : 3 * b ≤ n + 2)
    (ha : 1200000000 * (Q : Int) * (2 * (1200000000 * Q) + 1) ≤ a) (hb : 40000 * ((Q : Int) * a) ≤ b) (hX : excess (ga sa) a = 0)
    (hc : 4 * (crossings D : Int) ≤ tri a (3 * a - m) * tri b (3 * b - n)) :
    ∃ s : Int, 0 ≤ s ∧ Q * (1 + s) ≤ a ∧ Q * ((2 * a - 1 - s) * (tri a (3 * a - m) * tri b (3 * b - n) - 4 * crossings D)) ≤
      Q * ((2 * b + (2 * a - 1 - s)) * (2 * b + (2 * a - 1 - s))) + 6 * ((b : Int) * b) := by
  obtain ⟨s, s0, s1, k⟩ := h.wide_swap hQ hL hm hm2 hn hn2 ha hb hX hc
  have aQ := Int.mul_le_mul_of_nonneg_right (by omega : (1 : Int) ≤ Q) (by omega : 0 ≤ (a : Int))
  have sQ := Int.mul_le_mul_of_nonneg_right (by omega : (1 : Int) ≤ Q) (by omega : 0 ≤ 1 + s)
  have pp := Int.mul_nonneg (by omega : 0 ≤ (Q : Int)) (by decide : (0 : Int) ≤ 2 * (1200000000 * 1) + 1)
  have r1 : 1000 ≤ (a : Int) := by
    have q := Int.mul_le_mul (by omega : 1200000000 ≤ 1200000000 * (Q : Int)) (by omega : 1 ≤ 2 * (1200000000 * (Q : Int)) + 1) (by decide) (by omega)
    omega
  have j : 0 ≤ JV D sb sa := by
    have := h.swap_pos (by omega) hm hn (by omega) (by omega)
    unfold JV; omega
  refine ⟨s, s0, s1, Int.le_trans (Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_left (by omega) (by omega)) (by omega)) k⟩
end

/-! ## The theorem -/
/-- if a group of the first part is too large, then the drawing is not better than the construction -/
theorem wide_large {a b S M κ κ' : Int} (ha : 1000000000 ≤ a) (hab : a ≤ b) (hS : S = a + b) (k1 : κ * a ≤ S + a) (k2 : κ' ≤ 3) (k0 : 0 ≤ κ) (k0' : 0 ≤ κ')
    (hM : M = 2 * (3 * (2 * (5 * κ) + 1) * (3 * (2 * (5 * κ') + 1)))) : 90 * (S * M) + 86544 * (M * M) + 10368 ≤ b * b := by
  have m1 : M ≤ 5580 * κ + 558 := by
    have := Int.mul_le_mul_of_nonneg_left (by omega : 2 * (5 * κ') + 1 ≤ 31) (by omega : 0 ≤ 18 * (10 * κ + 1))
    rw [hM]; grind
  have M0 : 0 ≤ M := by
    have := Int.mul_nonneg (by omega : 0 ≤ 3 * (2 * (5 * κ) + 1)) (by omega : 0 ≤ 3 * (2 * (5 * κ') + 1)); omega
  have m2 : a * M ≤ 17298 * b := by
    have := Int.mul_le_mul_of_nonneg_left m1 (by omega : 0 ≤ a)
    have e : a * (5580 * κ + 558) = 5580 * (κ * a) + 558 * a := by grind
    omega
  have m3 : 1000000000 * M ≤ 17298 * b := Int.le_trans (Int.mul_le_mul_of_nonneg_right ha M0) m2
  have p1 := Int.mul_le_mul_of_nonneg_left m3 (by omega : 0 ≤ S)
  have p2 := Int.mul_le_mul_of_nonneg_right (by omega : S ≤ 2 * b) (by omega : 0 ≤ b)
  have p3 := Int.mul_le_mul m3 m3 (by omega) (by omega)
  have p4 := Int.mul_le_mul_of_nonneg_right (by omega : 1000000000 ≤ b) (by omega : 0 ≤ b)
  grind
/-- **A lower bound for `n` much larger than `m`**: `U - (1/6 + 1/(6 T)) n² / m`, where `U` is the number of crossings of the construction -/
theorem lower_bound_wide (T : Nat) (hT : 1 ≤ T) : ∃ N K : Nat, ∀ m n : Nat, N ≤ m → K * m ≤ n → ∀ D : BookDrawing m n 3,
    (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) * (6 * T * m) ≤ crossings D * (6 * T * m) + (T + 1) * (n * n) := by
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 100 * T := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = 1200000000 * Q := ⟨_, rfl⟩
  obtain ⟨N, h⟩ := optimal_close (320000 * Q + 1000000)
  refine ⟨N + 3 * (r * (2 * r + 1)) + 10000000000, 120000 * Q, fun m n hm hn D' => ?_⟩
  have r0 : r ≤ r * (2 * r + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have nm : m ≤ n := by
    have := Nat.mul_le_mul_right m (by omega : 1 ≤ 120000 * Q); omega
  obtain ⟨D, sb, sa, hD, hN⟩ := h m n (by omega) (by omega)
  have hm1 : m ≤ 3 * ((m + 2) / 3) := by omega
  have hm2 : 3 * ((m + 2) / 3) ≤ m + 2 := by omega
  have hn1 : n ≤ 3 * ((n + 2) / 3) := by omega
  have hn2 : 3 * ((n + 2) / 3) ≤ n + 2 := by omega
  have a0 : r * (2 * r + 1) ≤ (m + 2) / 3 := by omega
  have a1 : 1000000000 ≤ (m + 2) / 3 := by omega
  have b0 : 40000 * (Q * ((m + 2) / 3)) ≤ (n + 2) / 3 := by
    have k1 := Nat.mul_le_mul_left (40000 * Q) (by omega : (m + 2) / 3 ≤ m)
    have k2 : 40000 * Q * ((m + 2) / 3) = 40000 * (Q * ((m + 2) / 3)) := Nat.mul_assoc _ _ _
    have k3 : 120000 * Q * m = 3 * (40000 * Q * m) := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    omega
  generalize (m + 2) / 3 = a at *
  generalize (n + 2) / 3 = b at *
  have um := floor_any hm1 hm2 (by omega)
  have un := floor_any hn1 hn2 (by omega)
  have ut := Int.mul_le_mul um un (by omega) (Int.le_trans (by omega) um)
  refine Nat.le_trans ?_ (Nat.add_le_add_right (Nat.mul_le_mul_right _ (hD D')) _)
  generalize (m - 1) * (m - 2) / 6 = x at *
  generalize (n - 1) * (n - 2) / 6 = y at *
  have aQ : a ≤ Q * a := Nat.le_mul_of_pos_left _ (by omega)
  have hab : a ≤ b := by omega
  have ut' : 4 * ((x : Int) * y) ≤ tri a (3 * a - m) * tri b (3 * b - n) := by
    have : (2 * (x : Int)) * (2 * y) = 4 * (x * y) := by grind
    omega
  have key : 6 * (T : Int) * m * (x * y - crossings D) ≤ (T + 1) * (n * n) := by
    have triv : (x * y - crossings D : Int) ≤ 0 → 6 * (T : Int) * m * (x * y - crossings D) ≤ (T + 1) * (n * n) := fun g => by
      have k1 := Int.mul_nonneg (Int.mul_nonneg (by omega : 0 ≤ 6 * (T : Int)) (Int.natCast_nonneg m)) (by omega : 0 ≤ -(x * y - crossings D : Int))
      have k2 := Int.mul_nonneg (by omega : 0 ≤ (T : Int) + 1) (mul_self_nonneg (n : Int))
      rw [Int.mul_neg] at k1
      omega
    by_cases hc : 4 * (crossings D : Int) ≤ tri a (3 * a - m) * tri b (3 * b - n)
    · rcases (by have := (hN.up_a (by omega)).1; omega : excess (ga sa) a = 0 ∨ 1 ≤ excess (ga sa) a) with g | g
      · have ha' : 1200000000 * (Q : Int) * (2 * (1200000000 * Q) + 1) ≤ a := by
          have e : ((r * (2 * r + 1) : Nat) : Int) = r * (2 * r + 1) := by simp only [Int.natCast_mul, Int.natCast_add]; rfl
          rw [(by omega : 1200000000 * (Q : Int) = r), ← e]
          exact Int.ofNat_le.2 a0
        have hb' : 40000 * ((Q : Int) * a) ≤ b := by
          rw [← Int.natCast_mul]; omega
        obtain ⟨s, s0, s1, res⟩ := hN.wide_le (Q := Q) (by omega) (by omega) hm1 hm2 hn1 hn2 ha' hb' g hc
        have eQ : (Q : Int) = 100 * T := by omega
        rw [eQ] at s1 res hb'
        have k0 : 100 * T ≤ n := by
          have := Nat.le_mul_of_pos_right Q (by omega : 0 < a); omega
        exact wide_final (by omega) rfl s0 s1 (by omega) hb' res (by omega) (by omega) (by omega) (by omega)
      · refine triv ?_
        have q : a + b ≤ ((a + b) / a + 1) * a ∧ ((a + b) / a + 1) * a ≤ a + b + a := by
          have k1 := Nat.div_add_mod (a + b) a
          have k2 := Nat.mod_lt (a + b) (by omega : 0 < a)
          have k3 : ((a + b) / a + 1) * a = a * ((a + b) / a) + a := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
          omega
        generalize (a + b) / a + 1 = κ at *
        have e1 : ((κ * a : Nat) : Int) = (κ : Int) * a := Int.natCast_mul _ _
        obtain ⟨W, X, W0, _, X0, _, res⟩ := hN.coarse_sum (by omega) hm1 hn1 (δ := 1) (S := a + b) (κ := κ) (κ' := 2) (k := κ + 2) (by decide) (by omega) (by omega) hn2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        have num := wide_large (a := a) (b := b) (S := a + b) (M := M1 κ 2) (κ := κ) (κ' := 2) (by omega) (by omega) rfl (by omega) (by omega) (by omega) (by omega) rfl
        have u2 := mul_self_nonneg (a * excess (gb sb) b)
        have k1 := Int.mul_le_mul_of_nonneg_left g (Int.natCast_nonneg b)
        have k2 := Int.mul_le_mul (by omega : (b : Int) ≤ b * excess (ga sa) a) (by omega : (b : Int) ≤ b * excess (ga sa) a) (by omega) (by omega)
        omega
    · exact triv (by omega)
  refine Int.ofNat_le.1 ?_
  simp only [Int.natCast_add, Int.natCast_mul]
  have e : 6 * (T : Int) * m * (x * y - crossings D) = x * y * (6 * T * m) - crossings D * (6 * T * m) := by grind
  rw [e] at key
  show (x : Int) * y * (6 * T * m) ≤ crossings D * (6 * T * m) + (T + 1) * (n * n)
  omega
end BookCrossing.Stable
