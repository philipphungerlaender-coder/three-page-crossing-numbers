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

/-- A polynomial inequality for the combination of the two lower bounds, with `k = j + 2`, `t = s + 1` and `N = 4 k t - k + e`. -/
theorem final_poly (j s e f : Int) (hj : 0 ≤ j) (hs : 0 ≤ s) (he : 0 ≤ e) (hf : 0 ≤ f) (h : f = 4 * (j + 2) - e) (N : Int) (hN : N = 4 * (j + 2) * (s + 1) - (j + 2) + e) :
    (5 * j + 12) * ((8 * (j + 2) + 3) * (N * N * (N * N)) - 48 * ((j + 2) * (j + 2)) * (N * N * N)) ≤
      2 * ((j + 2) * (j + 2) * (j + 2)) * (5 * j * (12 * ((4 * s + 3) * (4 * s + 4) * (N * N)) + 3 * (j + 2) * ((4 * s + 3) * (4 * s + 4) * (4 * s + 5) * (4 * s + 6)) - 8 * (j + 2) * N * ((4 * s + 3) * (4 * s + 4) * (4 * s + 5))) +
        144 * (18 * ((s + 1) * (s + 1)) * (N * N) - (j + 2) * (9 * ((s + 1) * (s + 1)) * (2 * (3 * s + 4) * N - (3 * s + 4) * (3 * s + 4))))) := by
  refine Int.le_of_sub_nonneg ?_
  have e1 : 2 * ((j + 2) * (j + 2) * (j + 2)) * (5 * j * (12 * ((4 * s + 3) * (4 * s + 4) * (N * N)) + 3 * (j + 2) * ((4 * s + 3) * (4 * s + 4) * (4 * s + 5) * (4 * s + 6)) - 8 * (j + 2) * N * ((4 * s + 3) * (4 * s + 4) * (4 * s + 5))) +
        144 * (18 * ((s + 1) * (s + 1)) * (N * N) - (j + 2) * (9 * ((s + 1) * (s + 1)) * (2 * (3 * s + 4) * N - (3 * s + 4) * (3 * s + 4))))) -
      (5 * j + 12) * ((8 * (j + 2) + 3) * (N * N * (N * N)) - 48 * ((j + 2) * (j + 2)) * (N * N * N)) =
      (j + 2) * (j + 2) * (j + 2) * (j + 2) * (7680*(j*j*(s*s*s)) + 14720*(j*j*(s*s)) + 9120*(j*j*s) + 1800*(j*j) + 27840*(j*(s*s*s)) + 68416*(j*(s*s)) + 37248*(j*s) + 5409*j + 6432*(s*s*s*s) + 53952*(s*s*s) + 147744*(s*s) + 98496*s + 23004) +
      4 * ((j + 2) * (j + 2) * (j + 2)) * (e * (960*(j*j*(s*s)) + 2080*(j*j*s) + 1340*(j*j) + 2928*(j*(s*s)) + 8396*(j*s) + 5737*j + 576*(s*s) + 6576*s + 5244)) +
      192 * ((j + 2) * (j + 2) * (j + 2)) * (f * (s * s * s * (13 * j + 34))) +
      2 * ((j + 2) * (j + 2)) * (e * f * (960*(j*j*(s*s)) + 1040*(j*j*s) + 80*(j*j) + 4656*(j*(s*s)) + 4984*(j*s) + 373*j + 5760*(s*s) + 6432*s + 780)) +
      16 * (j + 2) * (e * f * (e * ((5 * j + 12) * (8*(j*s) + 5*j + 19*s + 13)))) +
      e * f * (e * e * ((5 * j + 12) * (8 * j + 19))) := by
    subst h; subst hN; grind
  rw [e1]
  have jj := Int.mul_nonneg hj hj
  have ss := Int.mul_nonneg hs hs
  have s3 := Int.mul_nonneg ss hs
  have s4 := Int.mul_nonneg s3 hs
  have m1 := Int.mul_nonneg jj s3
  have m2 := Int.mul_nonneg jj ss
  have m3 := Int.mul_nonneg jj hs
  have m4 := Int.mul_nonneg hj s3
  have m5 := Int.mul_nonneg hj ss
  have m6 := Int.mul_nonneg hj hs
  have hk : 0 ≤ j + 2 := by omega
  have k2 := Int.mul_nonneg hk hk
  have k3 := Int.mul_nonneg k2 hk
  have k4 := Int.mul_nonneg k3 hk
  have ef := Int.mul_nonneg he hf
  have t1 := Int.mul_nonneg k4 (show 0 ≤ 7680*(j*j*(s*s*s)) + 14720*(j*j*(s*s)) + 9120*(j*j*s) + 1800*(j*j) + 27840*(j*(s*s*s)) + 68416*(j*(s*s)) + 37248*(j*s) + 5409*j + 6432*(s*s*s*s) + 53952*(s*s*s) + 147744*(s*s) + 98496*s + 23004 by omega)
  have t2 := Int.mul_nonneg (Int.mul_nonneg (show (0 : Int) ≤ 4 by omega) k3) (Int.mul_nonneg he (show 0 ≤ 960*(j*j*(s*s)) + 2080*(j*j*s) + 1340*(j*j) + 2928*(j*(s*s)) + 8396*(j*s) + 5737*j + 576*(s*s) + 6576*s + 5244 by omega))
  have t3 := Int.mul_nonneg (Int.mul_nonneg (show (0 : Int) ≤ 192 by omega) k3) (Int.mul_nonneg hf (Int.mul_nonneg s3 (show 0 ≤ 13 * j + 34 by omega)))
  have t4 := Int.mul_nonneg (Int.mul_nonneg (show (0 : Int) ≤ 2 by omega) k2) (Int.mul_nonneg ef (show 0 ≤ 960*(j*j*(s*s)) + 1040*(j*j*s) + 80*(j*j) + 4656*(j*(s*s)) + 4984*(j*s) + 373*j + 5760*(s*s) + 6432*s + 780 by omega))
  have t5 := Int.mul_nonneg (Int.mul_nonneg (show (0 : Int) ≤ 16 by omega) hk) (Int.mul_nonneg ef (Int.mul_nonneg he (Int.mul_nonneg (show 0 ≤ 5 * j + 12 by omega) (show 0 ≤ 8*(j*s) + 5*j + 19*s + 13 by omega))))
  have t6 := Int.mul_nonneg ef (Int.mul_nonneg (Int.mul_nonneg he he) (Int.mul_nonneg (show 0 ≤ 5 * j + 12 by omega) (show 0 ≤ 8 * j + 19 by omega)))
  exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg t1 t2) t3) t4) t5) t6

/-- the combination of the two lower bounds: `5 (k - 2)` times the first one and `12` times the second one -/
theorem final_circle (j s e : Nat) (he : e ≤ 4 * (j + 2)) (N T S Φ : Int) (hN : N = 4 * (j + 2) * (s + 1) - (j + 2) + e)
    (a : 12 * ((4 * s + 3) * (4 * s + 3 + 1) * (N * N)) + 3 * (j + 2) * ((4 * s + 3) * (4 * s + 3 + 1) * (4 * s + 3 + 2) * (4 * s + 3 + 3)) ≤
      24 * T + 12 * S + 4 * (j + 2) * (N + N) * ((4 * s + 3) * (4 * s + 3 + 1) * (4 * s + 3 + 2)))
    (b : 2 * (3 * (s + 1) * (3 * s + 2 + 1)) * (N * N) + (j + 2) * Φ ≤ 2 * T + (j + 2) * (3 * (s + 1) * (3 * s + 2 + 1) * (N * (3 * s + 2 + 2) + (N - (3 * s + 2 + 2)) * (3 * (s + 1) + 1))) + 2 * Φ)
    (c : 5 * S ≤ 12 * Φ) :
    (8 * (j + 2) + 3) * (N * N * (N * N)) ≤ 48 * ((j + 2) * (j + 2) * (j + 2)) * T + 48 * ((j + 2) * (j + 2)) * (N * N * N) := by
  have h0 := final_poly j s e (4 * (j + 2) - e) (Int.natCast_nonneg j) (Int.natCast_nonneg s) (Int.natCast_nonneg e) (by omega) rfl N hN
  have h1 := Int.mul_nonneg (show (0 : Int) ≤ 5 * j by omega) (Int.sub_nonneg.2 a)
  have h2 := Int.mul_nonneg (show (0 : Int) ≤ 12 * j by omega) (Int.sub_nonneg.2 c)
  have h3 := Int.mul_nonneg (show (0 : Int) ≤ 144 by omega) (Int.sub_nonneg.2 b)
  have k3 : (0 : Int) ≤ 2 * ((j + 2) * (j + 2) * (j + 2)) := Int.mul_nonneg (by omega) (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega))
  have h4 := Int.mul_nonneg k3 (Int.add_nonneg (Int.add_nonneg h1 h2) h3)
  have h5 : (0 : Int) < 5 * j + 12 := by omega
  refine Int.le_of_sub_nonneg (Int.nonneg_of_mul_nonneg_right ?_ h5)
  have h6 := Int.add_nonneg (Int.sub_nonneg.2 h0) h4
  clear a b c h0 h1 h2 h3 h4 h5 k3 hN
  grind
/-- The lower bound for `K_{N,N}`, where `t` is an integer close to `N / (4 k)`. -/
theorem circle_bound {N k t e : Nat} (K : Circ N N) (pg : Nat → Nat → Nat) (hpg : ∀ a b, pg a b < k) (hk : 2 ≤ k) (ht : 1 ≤ t) (hN : N + k = 4 * k * t + e) (he : e ≤ 4 * k) :
    (8 * k + 3) * (N * N * (N * N)) ≤ 48 * (k * k * k) * TG (colK K pg k) k (N + N) + 48 * (k * k) * (N * N * N) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have hN' : 8 * s + 6 ≤ N := by
    have : 4 * (j + 2) * (s + 1) = 4 * (j * s) + 4 * j + 8 * s + 8 := by grind
    omega
  have a := first_lower K pg (j + 2) hpg (4 * s + 3) (by omega)
  have b := k_pages K (p := 3 * (s + 1)) (d := 3 * s + 2) (by omega) (by omega) (j + 2) pg fun x y _ _ => hpg x y
  have c := short_le_Phi K (t := s + 1) (by omega) (by omega)
  rw [crk_eq K pg (j + 2) hpg] at b
  rw [show 3 * (s + 1) - 1 = 3 * s + 2 by omega, show 4 * (s + 1) = 4 * s + 3 + 1 by omega] at c
  generalize TG (colK K pg (j + 2)) (j + 2) (N + N) = T at *
  generalize short K (4 * s + 3 + 1) = S at *
  generalize Phi K (3 * (s + 1)) (3 * s + 2) = Φ at *
  have hNi : (N : Int) = 4 * (j + 2) * (s + 1) - (j + 2) + e := by
    have : (N : Int) + (j + 2) = 4 * (j + 2) * (s + 1) + e := by exact_mod_cast hN
    omega
  refine Int.ofNat_le.1 ?_
  push_cast
  push_cast at b
  exact final_circle j s e (by omega) N T S Φ hNi (by exact_mod_cast a) b c
end BookCrossing.Every
