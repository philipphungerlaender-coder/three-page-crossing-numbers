import BookCrossing.Every.Kernel
/-! Two kinds of vertices on a circle: the numbers of pairs of different vertices with a given distance.

`β x` is the kind of the vertex at the position `x`, and the positions `x` and `x + N` are the same. -/
namespace BookCrossing.Every
open BookCrossing.Order

/-- `1` for two vertices of different kinds -/
def ne01 (β : Nat → Nat) (u v : Nat) : Nat := if β u = β v then 0 else 1
/-- number of positions `x < N` such that the vertices at `x` and `x + e` are of different kinds -/
def dist (β : Nat → Nat) (N e : Nat) : Nat := sumN N fun x => ne01 β x (x + e)
theorem ne01_symm (β : Nat → Nat) (u v : Nat) : ne01 β u v = ne01 β v u := by
  unfold ne01
  by_cases h : β u = β v
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right fun h1 => h h1.symm]
theorem ne01_self (β : Nat → Nat) (u : Nat) : ne01 β u u = 0 := ite_eq_left rfl
theorem dist_zero (β : Nat → Nat) (N : Nat) : dist β N 0 = 0 :=
  (sumN_congr (G := fun _ => 0) fun x _ => ne01_self β x).trans (sumN_zero N)

section
variable (β : Nat → Nat) (N : Nat) (hβ : ∀ x, β (x + N) = β x)
/-- a sum over one period -/
theorem sumN_period (H : Nat → Nat) (hH : ∀ x, H (x + N) = H x) : ∀ s, sumN N (fun x => H (x + s)) = sumN N H
  | 0 => rfl
  | s + 1 => by
    have ih := sumN_period H hH s
    have h1 := sumN_first (fun x => H (x + s)) N
    have h2 : sumN (N + 1) (fun x => H (x + s)) = sumN N (fun x => H (x + s)) + H (N + s) := rfl
    have h3 : H (N + s) = H (0 + s) := by rw [Nat.add_comm N s, hH, Nat.zero_add]
    have h4 : (sumN N fun x => H (x + (s + 1))) = sumN N fun i => H (i + 1 + s) := sumN_congr fun x _ => by rw [show x + (s + 1) = x + 1 + s by omega]
    rw [h4]; omega
include hβ
theorem dist_add (u v : Nat) : dist β N (u + v) ≤ dist β N u + dist β N v := by
  have h := sumN_period N (fun x => ne01 β x (x + v)) (fun x => by unfold ne01; rw [hβ, show x + N + v = x + v + N by omega, hβ]) u
  unfold dist
  rw [← h, ← sumN_add]
  refine sumN_le fun x _ => ?_
  show ne01 β x (x + (u + v)) ≤ ne01 β x (x + u) + ne01 β (x + u) (x + u + v)
  rw [show x + u + v = x + (u + v) by omega]
  unfold ne01
  by_cases h1 : β x = β (x + u)
  · rw [h1]; omega
  · rw [ite_eq_right h1]; split <;> omega
theorem dist_pairs (e : Nat) (h0 : 0 < e) (h1 : e < N) :
    dist β N e = t2 N fun u v => ne01 β u v * ((if v = u + e then 1 else 0) + if v = u + (N - e) then 1 else 0) := by
  have e1 : t2 N (fun u v => ne01 β u v * ((if v = u + e then 1 else 0) + if v = u + (N - e) then 1 else 0)) =
      t2 N (fun u v => if v = u + e then ne01 β u v else 0) + t2 N fun u v => if v = u + (N - e) then ne01 β u v else 0 := by
    rw [← t2_add]
    exact t2_congr fun u v _ _ => mul_ite_add _ _ _
  rw [e1, diag _ _ _ h0, diag _ _ _ (by omega), show N - (N - e) = e by omega]
  have h2 := sumN_split (fun x => ne01 β x (x + e)) (N - e) e
  rw [show N - e + e = N by omega] at h2
  unfold dist
  rw [h2]
  congr 1
  refine sumN_congr fun u _ => ?_
  rw [ne01_symm β u (u + (N - e))]
  unfold ne01
  rw [show N - e + u + e = u + N by omega, hβ, show N - e + u = u + (N - e) by omega]
/-- a sum over all pairs of different vertices as a sum over the distances -/
theorem pairs_dist (hN : 0 < N) (f : Nat → Nat) : (t2 N fun u v => ne01 β u v * (f (v - u) + f (N - (v - u)))) = sumN N fun e => f e * dist β N e := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rw [sumN_first, dist_zero, Nat.mul_zero, Nat.zero_add]
  have h1 : (sumN M fun i => f (i + 1) * dist β (M + 1) (i + 1)) =
      sumN M fun i => t2 (M + 1) fun u v => f (i + 1) * (ne01 β u v * ((if v = u + (i + 1) then 1 else 0) + if v = u + (M + 1 - (i + 1)) then 1 else 0)) :=
    sumN_congr fun i hi => by rw [dist_pairs β (M + 1) hβ (i + 1) (by omega) (by omega), t2_mul]
  rw [h1, ← t2_sumN]
  refine t2_congr fun u v huv hv => ?_
  have h2 := sum_single (fun i => f (i + 1)) (v - u - 1) M
  have h3 := sum_single (fun i => f (i + 1)) (M + 1 - (v - u) - 1) M
  rw [ite_eq_left (show v - u - 1 < M by omega), show v - u - 1 + 1 = v - u by omega] at h2
  rw [ite_eq_left (show M + 1 - (v - u) - 1 < M by omega), show M + 1 - (v - u) - 1 + 1 = M + 1 - (v - u) by omega] at h3
  rw [← h2, ← h3, ← sumN_add, ← sumN_mul]
  refine sumN_congr fun i hi => ?_
  have a1 : (v - u - 1 = i) ↔ v = u + (i + 1) := by omega
  have a2 : (M + 1 - (v - u) - 1 = i) ↔ v = u + (M + 1 - (i + 1)) := by omega
  simp only [a1, a2]
  by_cases b1 : v = u + (i + 1) <;> by_cases b2 : v = u + (M + 1 - (i + 1)) <;> simp only [b1, b2, ite_true, ite_false] <;> grind
omit hβ in
/-- only short distances count -/
theorem dist_short (f : Nat → Nat) (r : Nat) (hr : r ≤ N) (hf : ∀ e, r ≤ e → f e = 0) : (sumN N fun e => f e * dist β N e) = sumN r fun e => f e * dist β N e := by
  have h := sumN_split (fun e => f e * dist β N e) r (N - r)
  rw [show r + (N - r) = N by omega] at h
  rw [h, sumN_congr (n := N - r) (G := fun _ => 0) fun e _ => by rw [hf _ (by omega), Nat.zero_mul], sumN_zero, Nat.add_zero]
/-- the comparison of the two sums over the distances, for `r = 4 t` and `p = 3 t` -/
theorem compare (t : Nat) (h0 : 1 ≤ t) :
    (sumN (4 * t) fun e => 5 * ((4 * t - e) * (4 * t + 1 - e)) * dist β N e) ≤ sumN (4 * t) fun e => 36 * t * (3 * t + 1 - e) * dist β N e := by
  have h := ker_sum (dist β N) (dist_add β N hβ) t h0
  have e1 : (S (4 * t) fun e => ker t e * dist β N e) = S (4 * t) (fun e => ((36 * t * (3 * t + 1 - e) * dist β N e : Nat) : Int)) - S (4 * t) fun e => ((5 * ((4 * t - e) * (4 * t + 1 - e)) * dist β N e : Nat) : Int) := by
    rw [← S_sub]
    congr 1; funext e
    unfold ker
    rw [Int.sub_mul]
    simp only [Int.natCast_mul]
    rfl
  rw [e1, S_cast, S_cast] at h
  omega
end
end BookCrossing.Every
