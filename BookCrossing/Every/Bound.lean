import BookCrossing.Every.Crossings
/-! The two lower bounds for the number of crossings, in terms of the distances of the vertices, and their combination. -/
namespace BookCrossing.Every
open BookCrossing.Order

theorem sum_two : ∀ q, 3 * sumN (q + 1) (fun i => i * (i + 1)) = q * (q + 1) * (q + 2)
  | 0 => rfl
  | q + 1 => by
    have ih := sum_two q
    rw [show sumN (q + 1 + 1) (fun i => i * (i + 1)) = sumN (q + 1) (fun i => i * (i + 1)) + (q + 1) * (q + 1 + 1) from rfl, Nat.mul_add, ih]; grind
theorem sum_three : ∀ q, 4 * sumN (q + 1) (fun i => i * (i + 1) * (i + 2)) = q * (q + 1) * (q + 2) * (q + 3)
  | 0 => rfl
  | q + 1 => by
    have ih := sum_three q
    rw [show sumN (q + 1 + 1) (fun i => i * (i + 1) * (i + 2)) = sumN (q + 1) (fun i => i * (i + 1) * (i + 2)) + (q + 1) * (q + 1 + 1) * (q + 1 + 2) from rfl, Nat.mul_add, ih]; grind
theorem sum_one : ∀ q, 2 * sumN (q + 1) (fun i => i) = q * (q + 1)
  | 0 => rfl
  | q + 1 => by
    have ih := sum_one q
    rw [show sumN (q + 1 + 1) (fun i => i) = sumN (q + 1) (fun i => i) + (q + 1) from rfl, Nat.mul_add, ih]; grind
theorem sum_sub (e : Nat) : ∀ r, 2 * sumN r (fun i => i + 1 - e) = (r - e) * (r + 1 - e)
  | 0 => by rw [Nat.zero_sub, Nat.zero_mul]; rfl
  | r + 1 => by
    have ih := sum_sub e r
    rw [show sumN (r + 1) (fun i => i + 1 - e) = sumN r (fun i => i + 1 - e) + (r + 1 - e) from rfl, Nat.mul_add, ih]
    rcases Nat.lt_or_ge r e with h | h
    · rcases (by omega : e = r + 1 ∨ r + 1 < e) with h1 | h1
      · subst h1; simp
      · rw [show r + 1 - e = 0 by omega]; simp
    · obtain ⟨x, rfl⟩ : ∃ x, r = e + x := ⟨r - e, by omega⟩
      rw [show e + x - e = x by omega, show e + x + 1 - e = x + 1 by omega, show e + x + 1 + 1 - e = x + 2 by omega]; grind

section
variable {m n : Nat} (K : Circ m n) (pg : Nat → Nat → Nat) (k : Nat)
/-- the pairs of different vertices at a distance `e < r`, with the weight `(r - e) (r + 1 - e)` -/
def short (r : Nat) : Nat := sumN (m + n) fun e => (r - e) * (r + 1 - e) * dist (kind K) (m + n) e

theorem edges_ne01 : t2 (m + n) (fun u v => ne01 (kind K) u v) = m * n := by
  have h := sum_edges K (fun _ _ => 1) fun _ _ => rfl
  rw [sumN_congr (G := fun _ => n) fun a _ => by rw [sumN_const, Nat.mul_one], sumN_const] at h
  rw [h]; exact t2_congr fun u v _ _ => (Nat.mul_one _).symm
theorem level_loss (hpg : ∀ a b, pg a b < k) (hL : 0 < m + n) (i : Nat) :
    i * (m * n) ≤ (t2 (m + n) fun u v => if colK K pg k u v < k then lev (m + n) i u v else 0) + sumN (m + n) fun e => (i + 1 - e) * dist (kind K) (m + n) e := by
  rw [← pairs_dist (kind K) (m + n) (kind_per K) hL fun e => i + 1 - e, ← edges_ne01 K, ← t2_mul, ← t2_add]
  refine t2_le fun u v h1 h2 => ?_
  have h3 := colK_lt K pg k hpg u v
  unfold ne01
  by_cases h : kind K u = kind K v
  · rw [ite_eq_left h]; omega
  · rw [ite_eq_right h, ite_eq_left (h3.2 h)]
    unfold lev out; omega
theorem levels_sum (hpg : ∀ a b, pg a b < k) (hL : 0 < m + n) (q : Nat) :
    q * (q + 1) * (m * n) ≤ 2 * sumN (q + 1) (fun i => t2 (m + n) fun u v => if colK K pg k u v < k then lev (m + n) i u v else 0) + short K (q + 1) := by
  have h1 := sumN_le (n := q + 1) fun i _ => level_loss K pg k hpg hL i
  rw [sumN_add, sumN_mul_right (q + 1) (m * n) fun i => i, sumN_comm] at h1
  have h2 : 2 * (sumN (m + n) fun e => sumN (q + 1) fun i => (i + 1 - e) * dist (kind K) (m + n) e) = short K (q + 1) := by
    unfold short
    rw [← sumN_mul]
    refine sumN_congr fun e _ => ?_
    rw [sumN_mul_right, ← Nat.mul_assoc, sum_sub]
  have h3 := sum_one q
  have h4 : 2 * (sumN (q + 1) (fun i => i) * (m * n)) = q * (q + 1) * (m * n) := by rw [← Nat.mul_assoc, h3]
  omega
/-- The lower bound from the theorem on one page of `K_n`. -/
theorem first_lower (hpg : ∀ a b, pg a b < k) (q : Nat) (hq : 2 * q + 3 ≤ m + n) :
    12 * (q * (q + 1) * (m * n)) + 3 * k * (q * (q + 1) * (q + 2) * (q + 3)) ≤ 24 * TG (colK K pg k) k (m + n) + 12 * short K (q + 1) + 4 * k * (m + n) * (q * (q + 1) * (q + 2)) := by
  have h1 := levels_sum K pg k hpg (by omega) q
  have h2 := sumN_le (n := k) fun c _ => one_page (pg_le (colK K pg k) c) (m + n) q hq
  rw [sumN_add, sumN_const, ← TG_pages, sumN_comm] at h2
  have h3 : (sumN (q + 1) fun i => sumN k fun c => Y (BookCrossing.Every.pg (colK K pg k) c) (m + n) i + 2 * SQ (m + n) i) =
      sumN (q + 1) (fun i => t2 (m + n) fun u v => if colK K pg k u v < k then lev (m + n) i u v else 0) + k * (2 * sumN (q + 1) (SQ (m + n))) := by
    rw [← sumN_mul, ← sumN_mul, ← sumN_add]
    exact sumN_congr fun i _ => by rw [sumN_add, sumN_const, Y_pages_graph]
  have h4 : 6 * sumN (q + 1) (SQ (m + n)) = sumN (q + 1) fun i => i * (i + 1) * (i + 2) := by
    rw [← sumN_mul]; exact sumN_congr fun i hi => SQ_closed (m + n) i (by omega)
  have h5 : 6 * sumN (q + 1) (SP (m + n)) + sumN (q + 1) (fun i => i * (i + 1) * (i + 2)) = 3 * ((m + n) * sumN (q + 1) fun i => i * (i + 1)) := by
    rw [← sumN_mul, ← sumN_add, ← sumN_mul, ← sumN_mul]; exact sumN_congr fun i hi => SP_closed (m + n) i (by omega)
  have h6 := sum_two q
  have h7 := sum_three q
  rw [h3] at h2
  clear h3
  generalize sumN (q + 1) (fun i => t2 (m + n) fun u v => if colK K pg k u v < k then lev (m + n) i u v else 0) = v at *
  generalize sumN (q + 1) (SQ (m + n)) = x at *
  generalize sumN (q + 1) (SP (m + n)) = y at *
  generalize sumN (q + 1) (fun i => i * (i + 1) * (i + 2)) = z at *
  generalize sumN (q + 1) (fun i => i * (i + 1)) = w at *
  have h8 : 3 * k * (q * (q + 1) * (q + 2) * (q + 3)) = 12 * (k * z) := by rw [← h7]; grind
  have h9 : 4 * k * (m + n) * (q * (q + 1) * (q + 2)) = 4 * (k * (3 * ((m + n) * w))) := by rw [← h6]; grind
  have h10 : k * z = 6 * (k * x) := by rw [← h4]; grind
  rw [show k * (2 * x) = 2 * (k * x) by grind] at h2
  rw [h8, h9, ← h5, show k * (6 * y + z) = 6 * (k * y) + k * z by grind]
  omega
/-- the comparison of the two sums over the distances -/
theorem short_le_Phi {t : Nat} (ht : 1 ≤ t) (hL : 4 * t ≤ m + n) : 5 * ((short K (4 * t) : Nat) : Int) ≤ 12 * Phi K (3 * t) (3 * t - 1) := by
  have h1 := Phi_ge K (p := 3 * t) (d := 3 * t - 1) (by omega) (by omega)
  have h2 := compare (kind K) (m + n) (kind_per K) t ht
  rw [← dist_short (kind K) (m + n) (fun e => 5 * ((4 * t - e) * (4 * t + 1 - e))) (4 * t) hL fun e he => by rw [show 4 * t - e = 0 by omega, Nat.zero_mul],
    ← dist_short (kind K) (m + n) (fun e => 36 * t * (3 * t + 1 - e)) (4 * t) hL fun e he => by rw [show 3 * t + 1 - e = 0 by omega, Nat.mul_zero]] at h2
  have h3 : (sumN (m + n) fun e => 5 * ((4 * t - e) * (4 * t + 1 - e)) * dist (kind K) (m + n) e) = 5 * short K (4 * t) := by
    unfold short; rw [← sumN_mul]; exact sumN_congr fun e _ => Nat.mul_assoc _ _ _
  have h4 : (sumN (m + n) fun e => 36 * t * (3 * t + 1 - e) * dist (kind K) (m + n) e) = 12 * sumN (m + n) fun e => wt (3 * t) e * dist (kind K) (m + n) e := by
    rw [← sumN_mul]; exact sumN_congr fun e _ => by unfold wt; grind
  rw [h3, h4] at h2
  omega
end

/-- the combination of the two lower bounds: `5 (k - 2)` times the first one and `12` times the second one -/
theorem final_circle (j s : Nat) (T S Φ : Int)
    (a : (12 * ((4 * s + 3) * (4 * s + 3 + 1) * (4 * (j + 2) * (s + 1) * (4 * (j + 2) * (s + 1)))) + 3 * (j + 2) * ((4 * s + 3) * (4 * s + 3 + 1) * (4 * s + 3 + 2) * (4 * s + 3 + 3)) : Int) ≤
      24 * T + 12 * S + 4 * (j + 2) * (4 * (j + 2) * (s + 1) + 4 * (j + 2) * (s + 1)) * ((4 * s + 3) * (4 * s + 3 + 1) * (4 * s + 3 + 2)))
    (b : 2 * (3 * (s + 1) * (3 * s + 2 + 1)) * (4 * (j + 2) * (s + 1) * (4 * (j + 2) * (s + 1))) + (j + 2) * Φ ≤
      2 * T + (j + 2) * (3 * (s + 1) * (3 * s + 2 + 1) * (4 * (j + 2) * (s + 1) * (3 * s + 2 + 2) + (4 * (j + 2) * (s + 1) - (3 * s + 2 + 2)) * (3 * (s + 1) + 1))) + 2 * Φ)
    (c : 5 * S ≤ 12 * Φ) :
    16 * ((j + 2) * (8 * (j + 2) + 3)) * ((s + 1) * (s + 1) * ((s + 1) * (s + 1))) + 12 * ((j + 2) * (j + 2) * ((s + 1) * (s + 1))) ≤ 3 * T + 96 * ((j + 2) * (j + 2) * (j + 2) * ((s + 1) * (s + 1) * (s + 1))) := by
  have h1 := Int.mul_nonneg (show (0 : Int) ≤ 5 * j by omega) (Int.sub_nonneg.2 a)
  have h2 := Int.mul_nonneg (show (0 : Int) ≤ 12 * j by omega) (Int.sub_nonneg.2 c)
  have j0 : (0 : Int) ≤ j := Int.natCast_nonneg _
  have s0 : (0 : Int) ≤ s := Int.natCast_nonneg _
  have m1 := Int.mul_nonneg j0 j0
  have m2 := Int.mul_nonneg m1 j0
  have m3 := Int.mul_nonneg s0 s0
  have m4 := Int.mul_nonneg m2 m3
  have m5 := Int.mul_nonneg m2 s0
  have m6 := Int.mul_nonneg m1 m3
  have m7 := Int.mul_nonneg m1 s0
  have m8 := Int.mul_nonneg j0 m3
  have m9 := Int.mul_nonneg j0 s0
  have m10 := Int.mul_nonneg m3 s0
  have h3 : (0 : Int) ≤ 8 * (j + 2) * (s + 1) * (480 * (j * j * j * (s * s)) + 960 * (j * j * j * s) + 480 * (j * j * j) + 2592 * (j * j * (s * s)) + 5204 * (j * j * s) + 2612 * (j * j) + 4512 * (j * (s * s)) +
    8890 * (j * s) + 4363 * j + 402 * (s * s * s) + 4194 * (s * s) + 7056 * s + 3264) := Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
  have h4 : (0 : Int) < 8 * (5 * j + 12) := by omega
  refine Int.le_of_sub_nonneg (Int.nonneg_of_mul_nonneg_right ?_ h4)
  have h5 := Int.sub_nonneg.2 b
  clear a b c h4 j0 s0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10
  grind
/-- The lower bound for `K_{N,N}` with `N = 4 k t`. -/
theorem circle_bound {N k t : Nat} (K : Circ N N) (pg : Nat → Nat → Nat) (hpg : ∀ a b, pg a b < k) (hk : 2 ≤ k) (ht : 1 ≤ t) (hN : N = 4 * k * t) :
    16 * (k * (8 * k + 3)) * (t * t * (t * t)) + 12 * (k * k * (t * t)) ≤ 3 * TG (colK K pg k) k (N + N) + 96 * (k * k * k * (t * t * t)) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have hN' : 8 * (s + 1) ≤ N := by rw [hN]; exact Nat.mul_le_mul_right (s + 1) (by omega)
  have a := first_lower K pg (j + 2) hpg (4 * s + 3) (by omega)
  have b := k_pages K (p := 3 * (s + 1)) (d := 3 * s + 2) (by omega) (by omega) (j + 2) pg fun x y _ _ => hpg x y
  have c := short_le_Phi K (t := s + 1) (by omega) (by omega)
  rw [crk_eq K pg (j + 2) hpg] at b
  rw [show 3 * (s + 1) - 1 = 3 * s + 2 by omega, show 4 * (s + 1) = 4 * s + 3 + 1 by omega] at c
  generalize TG (colK K pg (j + 2)) (j + 2) (N + N) = T at *
  generalize short K (4 * s + 3 + 1) = S at *
  generalize Phi K (3 * (s + 1)) (3 * s + 2) = Φ at *
  have hNi : (N : Int) = 4 * (j + 2) * (s + 1) := by rw [hN]; push_cast; rfl
  have a' : (12 * ((4 * s + 3) * (4 * s + 3 + 1) * (N * N)) + 3 * (j + 2) * ((4 * s + 3) * (4 * s + 3 + 1) * (4 * s + 3 + 2) * (4 * s + 3 + 3)) : Int) ≤
      24 * T + 12 * S + 4 * (j + 2) * (N + N) * ((4 * s + 3) * (4 * s + 3 + 1) * (4 * s + 3 + 2)) := by exact_mod_cast a
  rw [hNi] at a' b
  refine Int.ofNat_le.1 ?_
  push_cast
  push_cast at b
  exact final_circle j s T S Φ a' b c
end BookCrossing.Every
