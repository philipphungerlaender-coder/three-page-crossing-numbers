import BookCrossing.Stable.Count
/-!
# Almost all drawings of `K_{3,4}` satisfy the certificate with equality

In a drawing with at most as many crossings as the construction, the sum of all terms of the certificate is small.
The terms are nonnegative integers, so almost all of them are 0.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

/-! ## Small properties -/
/-- numbers of tuples of smaller order than the number of all tuples -/
def low (m n : Nat) : Int := (m : Int) * m * ((n : Int) * n * n * n) + (m : Int) * m * m * ((n : Int) * n * n)
theorem low_tot (E K m n : Nat) (hm : 2 * (K * E) ≤ m) (hn : 2 * (K * E) ≤ n) : (K : Int) * (E * low m n) ≤ tot m n := by
  have hm' : (0 : Int) ≤ m := Int.natCast_nonneg _
  have hn' : (0 : Int) ≤ n := Int.natCast_nonneg _
  have h1 : 2 * ((K : Int) * E) ≤ m := by exact_mod_cast hm
  have h2 : 2 * ((K : Int) * E) ≤ n := by exact_mod_cast hn
  have p1 : (0 : Int) ≤ (m : Int) * m * ((n : Int) * n * n * n) := Int.mul_nonneg (Int.mul_nonneg hm' hm') (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hn' hn') hn') hn')
  have p2 : (0 : Int) ≤ (m : Int) * m * m * ((n : Int) * n * n) := Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hm' hm') hm') (Int.mul_nonneg (Int.mul_nonneg hn' hn') hn')
  have k1 := Int.mul_le_mul_of_nonneg_right h1 p1
  have k2 := Int.mul_le_mul_of_nonneg_right h2 p2
  have e1 : (m : Int) * ((m : Int) * m * ((n : Int) * n * n * n)) = tot m n := by unfold tot; grind
  have e2 : (n : Int) * ((m : Int) * m * m * ((n : Int) * n * n)) = tot m n := by unfold tot; grind
  rw [e1, Int.mul_assoc 2] at k1
  rw [e2, Int.mul_assoc 2] at k2
  have e3 : (K : Int) * (E * low m n) = (K : Int) * E * ((m : Int) * m * ((n : Int) * n * n * n)) + (K : Int) * E * ((m : Int) * m * m * ((n : Int) * n * n)) := by unfold low; grind
  omega
theorem Rare.of_low {P : Cf → Prop} (E : Nat) (h : ∀ (m n : Nat) (D : BookDrawing m n 3), crossings D ≤ U m n → cnt D P ≤ E * low m n) : Rare P := by
  intro K
  refine ⟨2 * (K * E), fun m n hm hn D hD => ?_⟩
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_left (h m n D hD) (Int.natCast_nonneg K)) (low_tot E K m n hm hn)

section
variable {m n : Nat} (D : BookDrawing m n 3)
theorem ties_a : ties D.a (List.finRange m) = m := by
  unfold ties
  rw [lsum_ext fun i => ties_inj D.a D.a_inj i, lsum_const, List.length_finRange]; simp
theorem ties_b : ties D.b (List.finRange n) = n := by
  unfold ties
  rw [lsum_ext fun i => ties_inj D.b D.b_inj i, lsum_const, List.length_finRange]; simp
theorem sum_ties : SS D (fun C => dl (fun a : Nat => C.x a) 0 1 2 + dl4 (fun b : Nat => C.y b) 0 1 2 3) ≤ 6 * low m n := by
  have h1 : SS D (fun C => dl (fun a : Nat => C.x a) 0 1 2) = 3 * (m * m) * ((n : Int) * n * n * n) := by
    show S3 (List.finRange m) (fun i0 i1 i2 => S4 (List.finRange n) fun _ _ _ _ => dl D.a i0 i1 i2) = _
    rw [S3_ext _ fun i0 i1 i2 => S4_const (List.finRange n) (dl D.a i0 i1 i2)]
    have h := S3_smul (List.finRange m) (((List.finRange n).length : Int) * (List.finRange n).length * (List.finRange n).length * (List.finRange n).length) (dl D.a)
    rw [dl_sum, ties_a] at h
    rw [S3_ext _ fun i0 i1 i2 => Int.mul_comm (dl D.a i0 i1 i2) _, h, List.length_finRange, List.length_finRange, Int.mul_comm]
  have h2 : SS D (fun C => dl4 (fun b : Nat => C.y b) 0 1 2 3) = 6 * ((n : Int) * n * n) * ((m : Int) * m * m) := by
    show S3 (List.finRange m) (fun _ _ _ => S4 (List.finRange n) (dl4 D.b)) = _
    rw [S3_const, dl4_sum, ties_b, List.length_finRange, List.length_finRange]
  rw [SS_add D (fun C => dl (fun a : Nat => C.x a) 0 1 2) fun C => dl4 (fun b : Nat => C.y b) 0 1 2 3, h1, h2]
  have hm' : (0 : Int) ≤ m := Int.natCast_nonneg _
  have hn' : (0 : Int) ≤ n := Int.natCast_nonneg _
  have p1 : (0 : Int) ≤ (m : Int) * m * ((n : Int) * n * n * n) := Int.mul_nonneg (Int.mul_nonneg hm' hm') (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hn' hn') hn') hn')
  have e1 : 3 * ((m : Int) * m) * ((n : Int) * n * n * n) = 3 * ((m : Int) * m * ((n : Int) * n * n * n)) := Int.mul_assoc _ _ _
  have e2 : 6 * ((n : Int) * n * n) * ((m : Int) * m * m) = 6 * ((m : Int) * m * m * ((n : Int) * n * n)) := by grind
  rw [e1, e2]; unfold low; omega
end
/-- tuples with equal vertices -/
theorem rare_equal : Rare fun C => ¬ Dist C := by
  refine Rare.of_low 6 fun m n D _ => Int.le_trans (SS_mono D fun i j => ?_) (sum_ties D)
  have h1 := dl_nonneg (fun a : Nat => (pull D i j).x a) 0 1 2
  have h2 := dl4_nonneg (fun b : Nat => (pull D i j).y b) 0 1 2 3
  by_cases h : Dist (pull D i j)
  · rw [ind_false fun k => k h]; omega
  · rw [ind_true h]
    by_cases h3 : Dst (fun a : Nat => (pull D i j).x a) 0 1 2
    · have := dl4_pos (fun b : Nat => (pull D i j).y b) 0 1 2 3 fun h4 => h ⟨h3, h4⟩
      omega
    · have := dl_pos (fun a : Nat => (pull D i j).x a) 0 1 2 h3
      omega

/-! ## The sum of the terms of the certificate -/
section
variable {ι κ : Type} (x : ι → Nat) (y : κ → Nat) (c : ι → κ → Nat) (I : List ι) (J : List κ)
theorem G'_sum : S3 I (fun i0 i1 i2 => S4 J fun j0 j1 j2 j3 => sym3 (fun i0 i1 i2 => sym4 (G' x y c i0 i1 i2) j0 j1 j2 j3) i0 i1 i2) ≤
    144 * (cA * (I.length * (J.length * J.length) * KS x y c I J) + cP * (I.length * I.length * (J.length * J.length) * SA c I J)
      - cQ * (I.length * (SA c I J * SA c I J)) - cB * ((I.length * I.length * I.length) * (J.length * J.length * J.length * J.length)))
      + 144 * (1000000000000 * S3 I fun i0 i1 i2 => S4 J fun j0 j1 j2 j3 => dl x i0 i1 i2 + dl4 y j0 j1 j2 j3) := by
  have h1 : (S3 I fun i0 i1 i2 => S4 J fun j0 j1 j2 j3 => sym3 (fun i0 i1 i2 => sym4 (G' x y c i0 i1 i2) j0 j1 j2 j3) i0 i1 i2) = 144 * S3 I fun i0 i1 i2 => S4 J (G' x y c i0 i1 i2) := by
    have e : ∀ i0 i1 i2, S4 J (fun j0 j1 j2 j3 => sym3 (fun i0 i1 i2 => sym4 (G' x y c i0 i1 i2) j0 j1 j2 j3) i0 i1 i2) = sym3 (fun i0 i1 i2 => 24 * S4 J (G' x y c i0 i1 i2)) i0 i1 i2 := by
      intro i0 i1 i2
      rw [S4_sym3_out J (fun i0 i1 i2 => sym4 (G' x y c i0 i1 i2))]
      exact sym3_ext (fun k0 k1 k2 => S4_sym4 J (G' x y c k0 k1 k2)) _ _ _
    rw [S3_ext I e]
    have := S3_sym3 I fun i0 i1 i2 => 24 * S4 J (G' x y c i0 i1 i2)
    rw [S3_smul] at this
    refine this.trans ?_
    omega
  have h2 : S3 I (fun i0 i1 i2 => S4 J (G' x y c i0 i1 i2)) = cA * (I.length * (J.length * J.length) * KS x y c I J) + cP * (I.length * I.length * (J.length * J.length) * SA c I J)
      - cQ * (I.length * (SA c I J * SA c I J)) - cB * ((I.length * I.length * I.length) * (J.length * J.length * J.length * J.length))
      - bs (fun w => bs fun o => S3 I fun i0 i1 i2 => S4 J (T1 x y c w o i0 i1 i2)) - bs (fun o => S3 I fun i0 i1 i2 => S4 J (T2 x y c o i0 i1 i2)) - bs (fun o => S3 I fun i0 i1 i2 => S4 J (T3 x y c o i0 i1 i2))
      + 1000000000000 * (3 * (I.length * ties x I) * (J.length * J.length * J.length * J.length) + 6 * (J.length * J.length * ties y J) * (I.length * I.length * I.length)) := by
    have e : ∀ i0 i1 i2, S4 J (G' x y c i0 i1 i2) = cA * S4 J (fun j0 j1 _ _ => K x y c i0 i1 j0 j1) + cP * S4 J (fun j0 j1 _ _ => Pa c i0 j0 j1) - cQ * S4 J (Pp c i0 i1) - cB * (J.length * J.length * J.length * J.length) - bs (fun w => bs fun o => S4 J (T1 x y c w o i0 i1 i2))
        - bs (fun o => S4 J (T2 x y c o i0 i1 i2)) - bs (fun o => S4 J (T3 x y c o i0 i1 i2)) + 1000000000000 * (dl x i0 i1 i2 * (J.length * J.length * J.length * J.length) + 6 * (J.length * J.length * ties y J)) := by
      intro i0 i1 i2
      have q1 : S4 J (fun j0 j1 j2 j3 => bs fun w => bs fun o => T1 x y c w o i0 i1 i2 j0 j1 j2 j3) = bs (fun w => bs fun o => S4 J (T1 x y c w o i0 i1 i2)) := by
        rw [S4_bs J fun w j0 j1 j2 j3 => bs fun o => T1 x y c w o i0 i1 i2 j0 j1 j2 j3]
        exact bs_ext fun w => S4_bs J fun o => T1 x y c w o i0 i1 i2
      show S4 J (fun j0 j1 j2 j3 => ((cA : Int) * K x y c i0 i1 j0 j1 + cP * Pa c i0 j0 j1 - cQ * Pp c i0 i1 j0 j1 j2 j3) - cB - bs (fun w => bs fun o => T1 x y c w o i0 i1 i2 j0 j1 j2 j3) - bs (fun o => T2 x y c o i0 i1 i2 j0 j1 j2 j3)
        - bs (fun o => T3 x y c o i0 i1 i2 j0 j1 j2 j3) + 1000000000000 * (dl x i0 i1 i2 + dl4 y j0 j1 j2 j3)) = _
      rw [S4_add J (fun j0 j1 j2 j3 => _ - _ - _ - _ - _) (fun j0 j1 j2 j3 => 1000000000000 * (dl x i0 i1 i2 + dl4 y j0 j1 j2 j3)),
        S4_sub J (fun j0 j1 j2 j3 => _ - _ - _ - _) (fun j0 j1 j2 j3 => bs fun o => T3 x y c o i0 i1 i2 j0 j1 j2 j3), S4_sub J (fun j0 j1 j2 j3 => _ - _ - _) (fun j0 j1 j2 j3 => bs fun o => T2 x y c o i0 i1 i2 j0 j1 j2 j3),
        S4_sub J (fun j0 j1 j2 j3 => _ - _) (fun j0 j1 j2 j3 => bs fun w => bs fun o => T1 x y c w o i0 i1 i2 j0 j1 j2 j3), S4_sub J (fun j0 j1 j2 j3 => _ + _ - _) (fun _ _ _ _ => (cB : Int)),
        S4_sub J (fun j0 j1 _ _ => _ + _) (fun j0 j1 j2 j3 => (cQ : Int) * Pp c i0 i1 j0 j1 j2 j3), S4_add J (fun j0 j1 _ _ => (cA : Int) * K x y c i0 i1 j0 j1) (fun j0 j1 _ _ => (cP : Int) * Pa c i0 j0 j1),
        S4_smul J (cA : Int) (fun j0 j1 _ _ => K x y c i0 i1 j0 j1), S4_smul J (cP : Int) (fun j0 j1 _ _ => Pa c i0 j0 j1), S4_smul J (cQ : Int) (Pp c i0 i1), S4_const, S4_smul J 1000000000000 (fun j0 j1 j2 j3 => dl x i0 i1 i2 + dl4 y j0 j1 j2 j3),
        S4_add J (fun _ _ _ _ => dl x i0 i1 i2) (fun j0 j1 j2 j3 => dl4 y j0 j1 j2 j3), S4_const, dl4_sum y J, q1, S4_bs J fun o => T2 x y c o i0 i1 i2, S4_bs J fun o => T3 x y c o i0 i1 i2]
    have r1 : S3 I (fun i0 i1 i2 => bs fun w => bs fun o => S4 J (T1 x y c w o i0 i1 i2)) = bs fun w => bs fun o => S3 I fun i0 i1 i2 => S4 J (T1 x y c w o i0 i1 i2) := by
      rw [S3_bs I fun w i0 i1 i2 => bs fun o => S4 J (T1 x y c w o i0 i1 i2)]
      exact bs_ext fun w => S3_bs I fun o i0 i1 i2 => S4 J (T1 x y c w o i0 i1 i2)
    rw [S3_ext I e, S3_add I (fun i0 i1 i2 => _ + _ - _ - _ - _ - _ - _) (fun i0 i1 i2 => 1000000000000 * _), S3_sub I (fun i0 i1 i2 => _ - _ - _ - _ - _), S3_sub I (fun i0 i1 i2 => _ - _ - _ - _), S3_sub I (fun i0 i1 i2 => _ - _ - _),
      S3_sub I (fun i0 i1 i2 => _ - _), S3_sub I (fun i0 i1 i2 => _ + _), S3_add I (fun i0 i1 i2 => (cA : Int) * _), S3_smul I (cA : Int), S3_smul I (cP : Int), S3_smul I (cQ : Int), K_sum, Pa_sum, Pp_sum, S3_const, S3_smul I 1000000000000, S3_add I (fun i0 i1 i2 => dl x i0 i1 i2 * _), S3_const, r1,
      S3_bs I fun o i0 i1 i2 => S4 J (T2 x y c o i0 i1 i2), S3_bs I fun o i0 i1 i2 => S4 J (T3 x y c o i0 i1 i2)]
    have h3 : S3 I (fun i0 i1 i2 => dl x i0 i1 i2 * ((J.length : Int) * J.length * J.length * J.length)) = 3 * (I.length * ties x I) * (J.length * J.length * J.length * J.length) := by
      have := S3_smul I ((J.length : Int) * J.length * J.length * J.length) (dl x)
      rw [dl_sum] at this
      rw [Int.mul_comm (3 * _), ← this]
      exact S3_ext I fun a b d => Int.mul_comm _ _
    rw [h3]
    have h4 : (cB : Int) * (J.length * J.length * J.length * J.length) * (I.length * I.length * I.length) = cB * ((I.length * I.length * I.length) * (J.length * J.length * J.length * J.length)) := by
      rw [Int.mul_assoc, Int.mul_comm ((J.length : Int) * J.length * J.length * J.length)]
    rw [h4]
  have h5 : S3 I (fun i0 i1 i2 => S4 J fun j0 j1 j2 j3 => dl x i0 i1 i2 + dl4 y j0 j1 j2 j3) =
      3 * (I.length * ties x I) * (J.length * J.length * J.length * J.length) + 6 * (J.length * J.length * ties y J) * (I.length * I.length * I.length) := by
    simp only [S4_add, S3_add, S4_const, dl4_sum, S3_const]
    have := S3_smul I ((J.length : Int) * J.length * J.length * J.length) (dl x)
    rw [dl_sum] at this
    rw [S3_ext I fun a b d => Int.mul_comm (dl x a b d) _, this]
    grind
  have t1 := bs_nonneg fun w => bs_nonneg fun o => T1_nonneg x y c I J w o
  have t2 := bs_nonneg fun o => T2_nonneg x y c I J o
  have t3 := bs_nonneg fun o => T3_nonneg x y c I J o
  rw [h5]
  omega
end

/-- the number of crossings of the construction is at most `m² n² / 36` -/
theorem U_le {m n : Nat} (hm : 0 < m) (hn : 0 < n) : 36 * U m n ≤ m * m * (n * n) := by
  have h : ∀ k : Nat, 0 < k → 6 * ((k - 1) * (k - 2) / 6) ≤ k * k := by
    intro k hk
    exact Nat.le_trans (Nat.mul_div_le _ 6) (Nat.mul_le_mul (by omega) (by omega))
  have h1 := Nat.mul_le_mul (h m hm) (h n hn)
  have e : 6 * ((m - 1) * (m - 2) / 6) * (6 * ((n - 1) * (n - 2) / 6)) = 36 * U m n := by unfold U; grind
  rw [e] at h1; exact h1

/-- the sum of the terms of the certificate, with the error term for equal vertices -/
def HH (C : Cf) : Int := sym3 (fun i0 i1 i2 => sym4 (G' C.x C.y C.c i0 i1 i2) 0 1 2 3) 0 1 2
theorem HH_sum {m n : Nat} (D : BookDrawing m n 3) (hD : crossings D ≤ U m n) : SS D HH ≤ 864000000000000 * low m n := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    show S3 (List.finRange 0) _ ≤ _
    have : low 0 n = 0 := by unfold low; simp
    rw [this]; exact Int.le_refl _
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have h1 : SS D HH = 0 := by
      show S3 (List.finRange m) (fun _ _ _ => 0) = 0
      rw [S3_const, Int.zero_mul]
    have h2 : low m 0 = 0 := by unfold low; simp
    rw [h1, h2]; exact Int.le_refl _
  have h1 := G'_sum D.a D.b (fun i j => (D.page i j).val) (List.finRange m) (List.finRange n)
  have h2 : KS D.a D.b (fun i j => (D.page i j).val) (List.finRange m) (List.finRange n) = 2 * (crossings D : Int) := two_crossings D
  have h3 := sum_ties D
  have h4 : S3 (List.finRange m) (fun i0 i1 i2 => S4 (List.finRange n) fun j0 j1 j2 j3 => dl D.a i0 i1 i2 + dl4 D.b j0 j1 j2 j3) ≤ 6 * low m n := h3
  have h5 : (36 : Int) * crossings D ≤ m * m * (n * n) := by exact_mod_cast Nat.le_trans (Nat.mul_le_mul_left 36 hD) (U_le hm hn)
  refine Int.le_trans (show SS D HH ≤ _ from h1) ?_
  rw [h2, List.length_finRange, List.length_finRange]
  have eA : (cA : Int) = 120 * cK := by decide
  have eB : 18 * (cB : Int) = 138 * cK := by decide
  have eP : (cP : Int) = 6 * cK := by decide
  have eQ : (cQ : Int) = 9 * cK := by decide
  have hK : (0 : Int) < cK := by decide
  rw [eA, eP, eQ]
  generalize S3 (List.finRange m) (fun i0 i1 i2 => S4 (List.finRange n) fun j0 j1 j2 j3 => dl D.a i0 i1 i2 + dl4 D.b j0 j1 j2 j3) = w at *
  generalize SA (fun i j => (D.page i j).val) (List.finRange m) (List.finRange n) = u at *
  generalize (crossings D : Int) = z at *
  generalize (cB : Int) = B at *
  generalize (cK : Int) = K at *
  have hm' : (0 : Int) < m := by omega
  have hn' : (0 : Int) < n := by omega
  generalize low m n = l at *
  generalize (m : Int) = a at *
  generalize (n : Int) = b at *
  have k1 : 0 ≤ K * (a * ((3 * u - a * (b * b)) * (3 * u - a * (b * b)))) := Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (mul_self_nonneg _))
  have k2 := Int.mul_le_mul_of_nonneg_left h5 (show 0 ≤ K * (a * (b * b)) from Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega))))
  have e1 : K * (a * ((3 * u - a * (b * b)) * (3 * u - a * (b * b)))) = 9 * (K * (a * (u * u))) - 6 * (K * (a * a * (b * b) * u)) + K * (a * a * a * (b * b * b * b)) := by grind
  have e2 : K * (a * (b * b)) * (36 * z) = 36 * (K * (a * (b * b) * z)) := by grind
  have e3 : K * (a * (b * b)) * (a * a * (b * b)) = K * (a * a * a * (b * b * b * b)) := by grind
  have e4 : 120 * K * (a * (b * b) * (2 * z)) = 240 * (K * (a * (b * b) * z)) := by grind
  have e5 : 6 * K * (a * a * (b * b) * u) = 6 * (K * (a * a * (b * b) * u)) := by grind
  have e6 : 9 * K * (a * (u * u)) = 9 * (K * (a * (u * u))) := by grind
  have e7 : 18 * (B * (a * a * a * (b * b * b * b))) = 138 * (K * (a * a * a * (b * b * b * b))) := by
    rw [← Int.mul_assoc, eB, Int.mul_assoc]
  rw [e1] at k1
  rw [e2, e3] at k2
  rw [e4, e5, e6]
  omega

/-- drawings of `K_{3,4}` for which the inequality of the certificate is strict -/
theorem rare_strict : Rare fun C => Dist C ∧ 1 ≤ H C.x C.y C.c 0 1 2 0 1 2 3 := by
  refine Rare.of_low 864000000000000 fun m n D hD => Int.le_trans (SS_mono D fun i j => ?_) (HH_sum D hD)
  have hg := pull_good D i j
  have h0 : 0 ≤ HH (pull D i j) := sym_nonneg _ _ _ hg.2 hg.1 0 1 2 0 1 2 3
  by_cases h : Dist (pull D i j) ∧ 1 ≤ H (pull D i j).x (pull D i j).y (pull D i j).c 0 1 2 0 1 2 3
  · rw [ind_true h]
    have h1 : H (pull D i j).x (pull D i j).y (pull D i j).c 0 1 2 0 1 2 3 ≤ HH (pull D i j) :=
      sym3_mono (fun i0 i1 i2 => sym4_mono (G_le (pull D i j).x (pull D i j).y (pull D i j).c hg.2 i0 i1 i2) 0 1 2 3) 0 1 2
    omega
  · rw [ind_false h]; exact h0
end BookCrossing.Stable
