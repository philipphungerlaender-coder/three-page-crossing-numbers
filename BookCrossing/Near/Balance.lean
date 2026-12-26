import BookCrossing.Near.Select
import BookCrossing.Stable.Almost
/-!
# Almost every vertex uses the three pages equally often

This follows from the square in the general lower bound.
-/
namespace BookCrossing.Struct
open BookCrossing BookCrossing.Num BookCrossing.Flag BookCrossing.Stable

section
variable {m n : Nat} (D : BookDrawing m n 3)
/-- number of pairs of edges at `x` on the same page -/
noncomputable def eqA (x : Fin m) : Nat := sumFin n fun y => cn fun y' => pg D x y' = pg D x y
theorem eqA_val (x : Fin m) : ∃ d : Nat → Nat, (∀ c, d c = cn fun y => pg D x y = c) ∧ d 0 + d 1 + d 2 = n ∧ eqA D x = d 0 * d 0 + d 1 * d 1 + d 2 * d 2 := by
  let d := fun c => cn fun y => pg D x y = c
  refine ⟨d, fun _ => rfl, ?_, ?_⟩
  · have h1 := cn_split (fun _ : Fin n => True) fun y => pg D x y = 0
    have h2 := cn_split (fun y => True ∧ ¬ pg D x y = 0) fun y => pg D x y = 1
    rw [cn_true] at h1
    have e0 : cn (fun y => True ∧ pg D x y = 0) = d 0 := cn_congr fun y => by simp
    have e1 : cn (fun y => (True ∧ ¬ pg D x y = 0) ∧ pg D x y = 1) = d 1 := cn_congr fun y => ⟨fun h => h.2, fun h => ⟨⟨trivial, by omega⟩, h⟩⟩
    have e2 : cn (fun y => (True ∧ ¬ pg D x y = 0) ∧ ¬ pg D x y = 1) = d 2 := cn_congr fun y => by
      have := pg_lt D x y
      exact ⟨fun h => by have := h.1.2; have := h.2; omega, fun h => ⟨⟨trivial, by omega⟩, by omega⟩⟩
    omega
  · have h : ∀ y, cn (fun y' => pg D x y' = pg D x y) = (if pg D x y = 0 then d 0 else 0) + ((if pg D x y = 1 then d 1 else 0) + if pg D x y = 2 then d 2 else 0) := by
      intro y
      have h3 := pg_lt D x y
      have h4 : pg D x y = 0 ∨ pg D x y = 1 ∨ pg D x y = 2 := by omega
      rcases h4 with h4 | h4 | h4 <;> rw [h4] <;> simp [d]
    have hs : ∀ c, sumFin n (fun y => if pg D x y = c then d c else 0) = d c * d c := by
      intro c
      show _ = cn (fun y => pg D x y = c) * d c
      unfold cn
      rw [← sum_mul_right]
      refine sumFin_congr fun y => ?_
      by_cases k : pg D x y = c <;> simp [k]
    unfold eqA
    rw [sumFin_congr h, sumFin_add, sumFin_add, hs, hs, hs]; omega
theorem sa_nat : ((sumFin m (eqA D) : Nat) : Int) = sa D := by
  unfold sa SA eqA cn
  have h : ∀ i j j', ((@ite Nat (pg D i j' = pg D i j) (Classical.propDecidable _) 1 0 : Nat) : Int) = Pa (fun i p => (D.page i p).val) i j j' := by
    intro i j j'
    show _ = t0 0 2 1 3 (D.page i j).val (D.page i j').val
    rw [t0_same]
    unfold sm pg
    by_cases e : (D.page i j).val = (D.page i j').val
    · simp [e]
    · have e' : ¬ (D.page i j').val = (D.page i j).val := fun h => e h.symm
      simp [e, e']
  simp only [sumFin, sum_eq_lsum, h]
/-- if the degrees at `x` are not balanced, the number of pairs is larger -/
theorem eqA_large {E : Nat} (x : Fin m) (h : ¬ BalA D E x) : n * n + 2 * (E * E) * (n * n) ≤ 2 * (E * E) * (3 * eqA D x) := by
  obtain ⟨d, hd, h1, h2⟩ := eqA_val D x
  have h3 : ∃ c, c < 3 ∧ ¬ (E * (3 * d c) ≤ E * n + n ∧ E * n ≤ E * (3 * d c) + n) := by
    refine Classical.byContradiction fun k => h fun c hc => ?_
    refine Classical.byContradiction fun k' => k ⟨c, hc, ?_⟩
    rw [hd]; exact k'
  obtain ⟨c, hc, h4⟩ := h3
  rw [h2]
  -- the square of the deviation
  have key : ∀ u v w : Nat, u + v + w = n → ¬ (E * (3 * u) ≤ E * n + n ∧ E * n ≤ E * (3 * u) + n) → n * n + 2 * (E * E) * (n * n) ≤ 2 * (E * E) * (3 * (u * u + v * v + w * w)) := by
    intro u v w hs hu
    have a1 : (n : Int) * n < (E * (3 * u - n)) * (E * (3 * u - n)) := by
      have hn : (0 : Int) ≤ n := Int.natCast_nonneg n
      by_cases b : E * (3 * u) ≤ E * n + n
      · have b2 : E * (3 * u) + n < E * n := Nat.lt_of_not_le fun k => hu ⟨b, k⟩
        have b3 : (E * (3 * u) : Int) + n < E * n := by exact_mod_cast b2
        have b4 : (E * (3 * u - n) : Int) < -n := by rw [Int.mul_sub]; omega
        have b5 := Int.mul_lt_mul' (a := (n : Int)) (c := -(E * (3 * u - n))) (b := (n : Int)) (d := -(E * (3 * u - n))) (by omega) (by omega) hn (by omega)
        rw [Int.neg_mul_neg] at b5; exact b5
      · have b2 : E * n + n < E * (3 * u) := Nat.lt_of_not_le b
        have b3 : (E * n : Int) + n < E * (3 * u) := by exact_mod_cast b2
        have b4 : (n : Int) < E * (3 * u - n) := by rw [Int.mul_sub]; omega
        exact Int.mul_lt_mul' (by omega) b4 hn (by omega)
    have a2 : (2 * (3 * (u * u + v * v + w * w)) : Int) = 2 * (n * n) + ((3 * u - n) * (3 * u - n) + 3 * ((v - w) * (v - w))) := by
      have hs' : (n : Int) = u + v + w := by exact_mod_cast hs.symm
      rw [hs']; grind
    have a3 := BookCrossing.mul_self_nonneg ((v : Int) - w)
    have a4 : (0 : Int) ≤ E * E := Int.mul_nonneg (Int.natCast_nonneg E) (Int.natCast_nonneg E)
    have a5 := Int.mul_nonneg a4 a3
    have a6 : (2 * (E * E) * (3 * (u * u + v * v + w * w)) : Int) = 2 * (E * E) * (n * n) + ((E * (3 * u - n)) * (E * (3 * u - n)) + 3 * (E * E * ((v - w) * (v - w)))) := by
      have : (2 * (E * E) * (3 * (u * u + v * v + w * w)) : Int) = E * E * (2 * (3 * (u * u + v * v + w * w))) := by grind
      rw [this, a2]; grind
    have a7 : ((n * n + 2 * (E * E) * (n * n) : Nat) : Int) ≤ ((2 * (E * E) * (3 * (u * u + v * v + w * w)) : Nat) : Int) := by
      push_cast
      omega
    exact_mod_cast a7
  have hc' : c = 0 ∨ c = 1 ∨ c = 2 := by omega
  rcases hc' with rfl | rfl | rfl
  · exact key _ _ _ h1 h4
  · have := key (d 1) (d 0) (d 2) (by omega) h4
    rw [show d 0 * d 0 + d 1 * d 1 + d 2 * d 2 = d 1 * d 1 + d 0 * d 0 + d 2 * d 2 by omega]; exact this
  · have := key (d 2) (d 0) (d 1) (by omega) h4
    rw [show d 0 * d 0 + d 1 * d 1 + d 2 * d 2 = d 2 * d 2 + d 0 * d 0 + d 1 * d 1 by omega]; exact this
theorem eqA_ge (x : Fin m) : n * n ≤ 3 * eqA D x := by
  obtain ⟨d, -, h1, h2⟩ := eqA_val D x
  rw [h2]
  have key : ∀ u v w : Int, (u + v + w) * (u + v + w) ≤ 3 * (u * u + v * v + w * w) := by
    intro u v w
    have a1 := BookCrossing.mul_self_nonneg (u - v)
    have a2 := BookCrossing.mul_self_nonneg (u - w)
    have a3 := BookCrossing.mul_self_nonneg (v - w)
    have e : 3 * (u * u + v * v + w * w) - (u + v + w) * (u + v + w) = (u - v) * (u - v) + (u - w) * (u - w) + (v - w) * (v - w) := by grind
    omega
  have h3 := key (d 0) (d 1) (d 2)
  rw [← h1]
  exact_mod_cast h3
theorem eqA_le (x : Fin m) : eqA D x ≤ n * n := by
  unfold eqA
  have h := sum_le fun y : Fin n => cn_le fun y' => pg D x y' = pg D x y
  rw [sum_const] at h
  exact h
theorem sa_le : sa D ≤ m * (n * n) := by
  rw [← sa_nat]
  have h := sum_le fun x : Fin m => eqA_le D x
  rw [sum_const] at h
  exact_mod_cast h
open Classical in
/-- the number of vertices with unbalanced degrees -/
theorem unbalanced_le (E : Nat) : (cn (fun x => ¬ BalA D E x) : Int) * (n * n) ≤ 2 * (E * E) * (3 * sa D - m * (n * n)) := by
  have h : ∀ x, 2 * (E * E) * (n * n) + (@ite Nat (¬ BalA D E x) (Classical.propDecidable _) 1 0) * (n * n) ≤ 2 * (E * E) * (3 * eqA D x) := by
    intro x
    by_cases b : BalA D E x
    · rw [ite_eq_right (fun h : ¬ BalA D E x => h b), Nat.zero_mul, Nat.add_zero]
      exact Nat.mul_le_mul_left _ (eqA_ge D x)
    · rw [ite_eq_left b, Nat.one_mul]
      have := eqA_large D x b
      omega
  have h1 := sum_le h
  rw [sumFin_add, sum_const, sum_mul_right, sum_mul, sum_mul] at h1
  have h2 : m * (2 * (E * E) * (n * n)) + cn (fun x => ¬ BalA D E x) * (n * n) ≤ 2 * (E * E) * (3 * sumFin m (eqA D)) := h1
  have h3 : ((m * (2 * (E * E) * (n * n)) + cn (fun x => ¬ BalA D E x) * (n * n) : Nat) : Int) ≤ ((2 * (E * E) * (3 * sumFin m (eqA D)) : Nat) : Int) := by exact_mod_cast h2
  simp only [Int.natCast_add, Int.natCast_mul] at h3
  rw [sa_nat] at h3
  have e : 2 * ((E : Int) * E) * (3 * sa D - m * (n * n)) = 2 * (E * E) * (3 * sa D) - m * (2 * (E * E) * (n * n)) := by grind
  rw [e]
  have h4 : ((2 : Nat) : Int) = 2 := rfl
  have h5 : ((3 : Nat) : Int) = 3 := rfl
  rw [h4, h5] at h3
  omega
end

theorem U_le (m n : Nat) : 36 * U m n ≤ m * m * (n * n) := by
  have h : ∀ m : Nat, 6 * ((m - 1) * (m - 2) / 6) ≤ m * m := fun m =>
    Nat.le_trans (Nat.mul_div_le _ _) (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _))
  have h1 := Nat.mul_le_mul (h m) (h n)
  unfold U
  have e : 6 * ((m - 1) * (m - 2) / 6) * (6 * ((n - 1) * (n - 2) / 6)) = 36 * ((m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6)) := by grind
  omega

theorem few_unbalanced_aux {m n : Nat} (D : BookDrawing m n 3) (E : Nat) (hc : crossings D ≤ U m n) (h1 : 4800000 * (E * E * (E * E)) ≤ m) (h2 : 4800000 * (E * E * (E * E)) ≤ n) (hm : 0 < m) (hn : 0 < n) :
    100 * cn (fun x => ¬ BalA D E x) ≤ m := by
  refine Classical.byContradiction fun hk => ?_
  have hk' : m + 1 ≤ 100 * cn (fun x => ¬ BalA D E x) := by omega
  have a1 := unbalanced_le D E
  have a2 := lower_bound_square D
  have a3 := sa_le D
  have a4 : sb D ≤ n * (m * m) := by rw [sb_eq]; exact sa_le (other D)
  have a5 : 36 * (crossings D : Int) ≤ m * m * (n * n) := by
    have := Nat.le_trans (Nat.mul_le_mul_left 36 hc) (U_le m n)
    exact_mod_cast this
  generalize cn (fun x => ¬ BalA D E x) = k at *
  generalize (crossings D : Int) = c at *
  generalize sa D = s at *
  generalize sb D = s' at *
  -- the square
  have hN : (0 : Int) < n := by exact_mod_cast hn
  have hM : (0 : Int) < m := by exact_mod_cast hm
  have b1 : 1080 * ((n : Int) * n * (4 * c + (s + s' - m * n))) ≤ 120 * (m * m * (n * n * (n * n))) + 1080 * (n * n * (m * n * (m + n))) := by
    have c1 : 4 * c + (s + s' - m * n) ≤ 4 * c + (m * n * (m + n)) := by
      have d1 : (m : Int) * n * (m + n) = m * (n * n) + n * (m * m) := by grind
      have d2 : (0 : Int) ≤ m * n := Int.mul_nonneg (by omega) (by omega)
      omega
    have c2 := Int.mul_le_mul_of_nonneg_left c1 (Int.mul_nonneg (by omega : (0 : Int) ≤ n) (by omega : (0 : Int) ≤ n))
    have c3 := Int.mul_le_mul_of_nonneg_left a5 (Int.mul_nonneg (by omega : (0 : Int) ≤ n) (by omega : (0 : Int) ≤ n))
    have d1 : (n : Int) * n * (4 * c + m * n * (m + n)) = 4 * (n * n * c) + n * n * (m * n * (m + n)) := by grind
    have d2 : (n : Int) * n * (36 * c) = 36 * (n * n * c) := by grind
    have d3 : (n : Int) * n * (m * m * (n * n)) = m * m * (n * n * (n * n)) := by grind
    omega
  have b2 : (3 * s - m * (n * n)) * (3 * s - m * (n * n)) ≤ 60 * (n * n * (m * n * (m + n))) := by omega
  generalize 3 * s - m * (n * n) = X at *
  have b3 : (0 : Int) ≤ k * (n * n) := Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega))
  have b4 : ((k : Int) * (n * n)) * (k * (n * n)) ≤ (2 * (E * E) * X) * (2 * (E * E) * X) := Int.mul_le_mul a1 a1 b3 (Int.le_trans b3 a1)
  have b5 : (2 * ((E : Int) * E) * X) * (2 * (E * E) * X) = 4 * (E * E * (E * E)) * (X * X) := by grind
  have hE : (0 : Int) ≤ E * E * (E * E) := Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (Int.mul_nonneg (by omega) (by omega))
  have b6 := Int.mul_le_mul_of_nonneg_left b2 (by omega : (0 : Int) ≤ 4 * (E * E * (E * E)))
  have e0 : ((E * E * (E * E) : Nat) : Int) = (E : Int) * E * (E * E) := by simp only [Int.natCast_mul]
  have h1' : 4800000 * ((E : Int) * E * (E * E)) ≤ m := by rw [← e0]; omega
  have h2' : 4800000 * ((E : Int) * E * (E * E)) ≤ n := by rw [← e0]; omega
  have hk2 : (m : Int) + 1 ≤ 100 * k := by exact_mod_cast hk'
  generalize (E : Int) * E * (E * E) = e at *
  -- divide by `n ^ 3`
  have b7 : (n * n * n : Int) * (k * k * n) ≤ (n * n * n) * (240 * e * (m * (m + n))) := by
    have d1 : (n * n * n : Int) * (k * k * n) = (k * (n * n)) * (k * (n * n)) := by grind
    have d2 : (n * n * n : Int) * (240 * e * (m * (m + n))) = 4 * e * (60 * (n * n * (m * n * (m + n)))) := by grind
    rw [d1, d2]; omega
  have b8 : (k * k * n : Int) ≤ 240 * e * (m * (m + n)) := Int.le_of_mul_le_mul_left b7 (Int.mul_pos (Int.mul_pos hN hN) hN)
  have b9 : (m : Int) * m < (100 * k) * (100 * k) := Int.mul_lt_mul' (by omega) (by omega) (by omega) (by omega)
  have b10 := Int.mul_lt_mul_of_pos_right b9 hN
  have d1 : (100 * (k : Int)) * (100 * k) * n = 10000 * (k * k * n) := by grind
  have b11 : (m : Int) * (m * n) < m * (2400000 * e * (m + n)) := by
    have d2 : (m : Int) * (2400000 * e * (m + n)) = 10000 * (240 * e * (m * (m + n))) := by grind
    have d3 : (m : Int) * (m * n) = m * m * n := by grind
    omega
  have b12 : (m : Int) * n < 2400000 * e * (m + n) := Int.lt_of_mul_lt_mul_left b11 (by omega)
  have b13 := Int.mul_le_mul_of_nonneg_right h1' (by omega : (0 : Int) ≤ n)
  have b14 := Int.mul_le_mul_of_nonneg_left h2' (by omega : (0 : Int) ≤ m)
  have d4 : 2 * (2400000 * e * ((m : Int) + n)) = 4800000 * e * n + m * (4800000 * e) := by grind
  omega

theorem balA_other {m n : Nat} (D : BookDrawing m n 3) (E : Nat) (y : Fin n) : BalA (other D) E y ↔ BalB D E y := Iff.rfl

/-- almost all vertices of a good drawing use the pages equally often -/
theorem few_unbalanced (E : Nat) : ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → ∀ D : BookDrawing m n 3, crossings D ≤ U m n → 100 * cn (fun x => ¬ BalA D E x) ≤ m ∧ 100 * cn (fun y => ¬ BalB D E y) ≤ n := by
  refine ⟨4800000 * (E * E * (E * E)) + 1, fun m n hm hn D hD => ⟨few_unbalanced_aux D E hD (by omega) (by omega) (by omega) (by omega), ?_⟩⟩
  have h := few_unbalanced_aux (other D) E (by rw [crossings_other]; unfold U at hD ⊢; rw [Nat.mul_comm]; exact hD) (by omega) (by omega) (by omega) (by omega)
  exact h
end BookCrossing.Struct
