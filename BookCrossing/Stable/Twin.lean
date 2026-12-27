import BookCrossing.Stable.Count
/-!
# Doubling a vertex

If many tuples have a certain pattern, then many tuples have the pattern in which one vertex is left out and another vertex `v` of the same part occurs twice:
for fixed other vertices, any two choices of `v` lie in the same gap and have the same pages.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

/-! ## The inequality -/
section
variable {k : Nat} (p q : Fin k → Fin k → Prop)
theorem twin_sum (h : ∀ u w u' w', u ≠ u' → p u w → p u' w' → q u u' ∨ q u' u) (K : Int) (hK : 0 ≤ K) :
    2 * K * lsum (fun u => lsum (fun w => ind (p u w)) (List.finRange k)) (List.finRange k) ≤
      K * K * (k + 2 * lsum (fun u => lsum (fun w => ind (q u w)) (List.finRange k)) (List.finRange k)) + k * k := by
  let L := List.finRange k
  have hl : (L.length : Int) = k := by rw [List.length_finRange]
  let v : Fin k → Int := fun u => ind (∃ w, p u w)
  have h1 : lsum (fun u => lsum (fun w => ind (p u w)) L) L ≤ k * lsum v L := by
    rw [← lsum_smul]
    refine lsum_mono fun u _ => ?_
    have h2 := lsum_mono (F := fun w => ind (p u w)) (G := fun _ => v u) (L := L) fun w _ => ind_mono fun hw => ⟨w, hw⟩
    rw [lsum_const, hl, Int.mul_comm] at h2
    exact h2
  have h3 : lsum v L * lsum v L ≤ k + 2 * lsum (fun u => lsum (fun w => ind (q u w)) L) L := by
    rw [← lsum_mul]
    have h4 : lsum (fun u => lsum (fun u' => v u * v u') L) L ≤ lsum (fun u => lsum (fun u' => (if u = u' then 1 else 0) + ind (q u u') + ind (q u' u)) L) L := by
      refine lsum_mono fun u _ => lsum_mono fun u' _ => ?_
      have b1 := ind_bound (q u u')
      have b2 := ind_bound (q u' u)
      by_cases hu : ∃ w, p u w
      · by_cases hu' : ∃ w, p u' w
        · have e : v u * v u' = 1 := by
            show ind _ * ind _ = 1
            rw [ind_true hu, ind_true hu']; rfl
          rw [e]
          by_cases huu : u = u'
          · rw [ite_eq_left huu]; omega
          · rw [ite_eq_right huu]
            obtain ⟨w, hw⟩ := hu
            obtain ⟨w', hw'⟩ := hu'
            rcases h u w u' w' huu hw hw' with hq | hq
            · rw [ind_true hq]; omega
            · rw [ind_true hq]; omega
        · have e : v u * v u' = 0 := by
            show ind _ * ind _ = 0
            rw [ind_false hu', Int.mul_zero]
          rw [e]; split <;> omega
      · have e : v u * v u' = 0 := by
          show ind _ * ind _ = 0
          rw [ind_false hu, Int.zero_mul]
        rw [e]; split <;> omega
    have h5 : lsum (fun u => lsum (fun u' => (if u = u' then 1 else 0) + ind (q u u') + ind (q u' u)) L) L = k + 2 * lsum (fun u => lsum (fun w => ind (q u w)) L) L := by
      have e1 : ∀ u : Fin k, lsum (fun u' => (if u = u' then (1 : Int) else 0) + ind (q u u') + ind (q u' u)) L = 1 + lsum (fun u' => ind (q u u')) L + lsum (fun u' => ind (q u' u)) L := by
        intro u; rw [lsum_add, lsum_add, lsum_fin]
      rw [lsum_ext e1, lsum_add, lsum_add, lsum_const, hl, lsum_comm (fun u u' => ind (q u' u)) L L]
      omega
    omega
  have h6 := mul_self_nonneg (K * lsum v L - k)
  have e2 : (K * lsum v L - k) * (K * lsum v L - k) = K * K * (lsum v L * lsum v L) - 2 * (K * (k * lsum v L)) + k * k := by grind
  have h7 := Int.mul_le_mul_of_nonneg_left h1 hK
  have h8 := Int.mul_le_mul_of_nonneg_left h3 (Int.mul_nonneg hK hK)
  show 2 * K * lsum (fun u => lsum (fun w => ind (p u w)) L) L ≤ K * K * (k + 2 * lsum (fun u => lsum (fun w => ind (q u w)) L) L) + k * k
  rw [Int.mul_assoc 2 K]
  omega
end

section
variable {m n : Nat} (D : BookDrawing m n 3)
theorem SS_a (F : Cf → Int) : SS D F = S4 (List.finRange n) fun j0 j1 j2 j3 => lsum (fun i0 => lsum (fun i1 => lsum (fun i2 => F (pull D (e3 i0 i1 i2) (e4 j0 j1 j2 j3))) (List.finRange m)) (List.finRange m)) (List.finRange m) :=
  S3_S4_comm _ _ fun i0 i1 i2 j0 j1 j2 j3 => F (pull D (e3 i0 i1 i2) (e4 j0 j1 j2 j3))
theorem SS_b (F : Cf → Int) : SS D F = S3 (List.finRange m) fun i0 i1 i2 => lsum (fun j0 => lsum (fun j1 => lsum (fun j2 => lsum (fun j3 => F (pull D (e3 i0 i1 i2) (e4 j0 j1 j2 j3))) (List.finRange n)) (List.finRange n)) (List.finRange n)) (List.finRange n) := rfl

/-- the vertices with the numbers 1 and 2 of the first part -/
theorem cnt_twinA (P Q : Cf → Prop) (h : ∀ i0 u w u' w' j, u ≠ u' → P (pull D (e3 i0 u w) j) → P (pull D (e3 i0 u' w') j) → Q (pull D (e3 i0 u u') j) ∨ Q (pull D (e3 i0 u' u) j))
    (K : Int) (hK : 0 ≤ K) : 2 * K * cnt D P ≤ K * K * (m * (m * ((n : Int) * n * n * n))) + 2 * (K * K) * cnt D Q + tot m n := by
  have h1 : 2 * K * cnt D P ≤ S4 (List.finRange n) fun j0 j1 j2 j3 => lsum (fun i0 =>
      K * K * (m + 2 * lsum (fun u => lsum (fun w => ind (Q (pull D (e3 i0 u w) (e4 j0 j1 j2 j3)))) (List.finRange m)) (List.finRange m)) + m * m) (List.finRange m) := by
    unfold cnt
    rw [SS_a, ← S4_smul]
    refine S4_mono _ fun j0 j1 j2 j3 => ?_
    rw [← lsum_smul]
    exact lsum_mono fun i0 _ => twin_sum _ _ (fun u w u' w' => h i0 u w u' w' _) K hK
  have h2 : (S4 (List.finRange n) fun j0 j1 j2 j3 => lsum (fun i0 =>
      K * K * (m + 2 * lsum (fun u => lsum (fun w => ind (Q (pull D (e3 i0 u w) (e4 j0 j1 j2 j3)))) (List.finRange m)) (List.finRange m)) + m * m) (List.finRange m)) =
      K * K * (m * (m * ((n : Int) * n * n * n))) + 2 * (K * K) * cnt D Q + tot m n := by
    have e : ∀ z : Int, K * K * (m + 2 * z) + m * m = (K * K * m + m * m) + 2 * (K * K) * z := fun z => by grind
    simp only [e, lsum_add, lsum_smul, lsum_const, S4_add, S4_smul, S4_const, List.length_finRange]
    have e2 := SS_a D fun C => ind (Q C)
    unfold cnt
    rw [e2]
    generalize (S4 (List.finRange n) fun j0 j1 j2 j3 => lsum (fun i0 => lsum (fun i1 => lsum (fun i2 => ind (Q (pull D (e3 i0 i1 i2) (e4 j0 j1 j2 j3)))) (List.finRange m)) (List.finRange m)) (List.finRange m)) = z
    unfold tot; grind
  omega
/-- the vertices with the numbers 2 and 3 of the second part -/
theorem cnt_twinB (P Q : Cf → Prop) (h : ∀ i j0 j1 u w u' w', u ≠ u' → P (pull D i (e4 j0 j1 u w)) → P (pull D i (e4 j0 j1 u' w')) → Q (pull D i (e4 j0 j1 u u')) ∨ Q (pull D i (e4 j0 j1 u' u)))
    (K : Int) (hK : 0 ≤ K) : 2 * K * cnt D P ≤ K * K * (n * (n * n) * ((m : Int) * m * m)) + 2 * (K * K) * cnt D Q + tot m n := by
  have h1 : 2 * K * cnt D P ≤ S3 (List.finRange m) fun i0 i1 i2 => lsum (fun j0 => lsum (fun j1 =>
      K * K * (n + 2 * lsum (fun u => lsum (fun w => ind (Q (pull D (e3 i0 i1 i2) (e4 j0 j1 u w)))) (List.finRange n)) (List.finRange n)) + n * n) (List.finRange n)) (List.finRange n) := by
    unfold cnt
    rw [SS_b, ← S3_smul]
    refine S3_mono _ fun i0 i1 i2 => ?_
    rw [← lsum_smul]
    refine lsum_mono fun j0 _ => ?_
    rw [← lsum_smul]
    exact lsum_mono fun j1 _ => twin_sum _ _ (fun u w u' w' => h _ j0 j1 u w u' w') K hK
  have h2 : (S3 (List.finRange m) fun i0 i1 i2 => lsum (fun j0 => lsum (fun j1 =>
      K * K * (n + 2 * lsum (fun u => lsum (fun w => ind (Q (pull D (e3 i0 i1 i2) (e4 j0 j1 u w)))) (List.finRange n)) (List.finRange n)) + n * n) (List.finRange n)) (List.finRange n)) =
      K * K * (n * (n * n) * ((m : Int) * m * m)) + 2 * (K * K) * cnt D Q + tot m n := by
    have e : ∀ z : Int, K * K * (n + 2 * z) + n * n = (K * K * n + n * n) + 2 * (K * K) * z := fun z => by grind
    simp only [e, lsum_add, lsum_smul, lsum_const, S3_add, S3_smul, S3_const, List.length_finRange]
    have e2 := SS_b D fun C => ind (Q C)
    unfold cnt
    rw [e2]
    generalize (S3 (List.finRange m) fun i0 i1 i2 => lsum (fun j0 => lsum (fun j1 => lsum (fun j2 => lsum (fun j3 => ind (Q (pull D (e3 i0 i1 i2) (e4 j0 j1 j2 j3)))) (List.finRange n)) (List.finRange n)) (List.finRange n)) (List.finRange n)) = z
    unfold tot; grind
  omega
end

theorem Rare.twinA {P Q : Cf → Prop} (hQ : Rare Q)
    (h : ∀ (m n : Nat) (D : BookDrawing m n 3) i0 u w u' w' j, u ≠ u' → P (pull D (e3 i0 u w) j) → P (pull D (e3 i0 u' w') j) → Q (pull D (e3 i0 u u') j) ∨ Q (pull D (e3 i0 u' u) j)) : Rare P := by
  intro K
  obtain ⟨N, hN⟩ := hQ (4 * (K * K))
  refine ⟨N + 2 * (K * K), fun m n hm hn D hD => ?_⟩
  have h1 := hN m n (by omega) (by omega) D (hD.mono (Nat.le_add_right _ _))
  have h2 := cnt_twinA D P Q (h m n D) K (Int.natCast_nonneg K)
  have h3 : 2 * ((K : Int) * K * (m * (m * ((n : Int) * n * n * n)))) ≤ tot m n := by
    have h4 : 2 * ((K : Int) * K) ≤ m := by exact_mod_cast (by omega : 2 * (K * K) ≤ m)
    have hn' : (0 : Int) ≤ n := Int.natCast_nonneg _
    have hm' : (0 : Int) ≤ m := Int.natCast_nonneg _
    have h5 : (0 : Int) ≤ m * (m * ((n : Int) * n * n * n)) := Int.mul_nonneg hm' (Int.mul_nonneg hm' (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hn' hn') hn') hn'))
    have h6 := Int.mul_le_mul_of_nonneg_right h4 h5
    have e : (m : Int) * (m * (m * ((n : Int) * n * n * n))) = tot m n := by unfold tot; grind
    rw [e, Int.mul_assoc 2] at h6
    exact h6
  have e : ((4 * (K * K) : Nat) : Int) * cnt D Q = 4 * ((K : Int) * K * cnt D Q) := by rw [Int.natCast_mul, Int.natCast_mul, Int.mul_assoc]; rfl
  rw [e] at h1
  rw [Int.mul_assoc 2 (K : Int), Int.mul_assoc 2 ((K : Int) * K)] at h2
  omega
theorem Rare.twinB {P Q : Cf → Prop} (hQ : Rare Q)
    (h : ∀ (m n : Nat) (D : BookDrawing m n 3) i j0 j1 u w u' w', u ≠ u' → P (pull D i (e4 j0 j1 u w)) → P (pull D i (e4 j0 j1 u' w')) → Q (pull D i (e4 j0 j1 u u')) ∨ Q (pull D i (e4 j0 j1 u' u))) : Rare P := by
  intro K
  obtain ⟨N, hN⟩ := hQ (4 * (K * K))
  refine ⟨N + 2 * (K * K), fun m n hm hn D hD => ?_⟩
  have h1 := hN m n (by omega) (by omega) D (hD.mono (Nat.le_add_right _ _))
  have h2 := cnt_twinB D P Q (h m n D) K (Int.natCast_nonneg K)
  have h3 : 2 * ((K : Int) * K * (n * (n * n) * ((m : Int) * m * m))) ≤ tot m n := by
    have h4 : 2 * ((K : Int) * K) ≤ n := by exact_mod_cast (by omega : 2 * (K * K) ≤ n)
    have hn' : (0 : Int) ≤ n := Int.natCast_nonneg _
    have hm' : (0 : Int) ≤ m := Int.natCast_nonneg _
    have h5 : (0 : Int) ≤ n * (n * n) * ((m : Int) * m * m) := Int.mul_nonneg (Int.mul_nonneg hn' (Int.mul_nonneg hn' hn')) (Int.mul_nonneg (Int.mul_nonneg hm' hm') hm')
    have h6 := Int.mul_le_mul_of_nonneg_right h4 h5
    have e : (n : Int) * (n * (n * n) * ((m : Int) * m * m)) = tot m n := by unfold tot; grind
    rw [e, Int.mul_assoc 2] at h6
    exact h6
  have e : ((4 * (K * K) : Nat) : Int) * cnt D Q = 4 * ((K : Int) * K * cnt D Q) := by rw [Int.natCast_mul, Int.natCast_mul, Int.mul_assoc]; rfl
  rw [e] at h1
  rw [Int.mul_assoc 2 (K : Int), Int.mul_assoc 2 ((K : Int) * K)] at h2
  omega
end BookCrossing.Stable
