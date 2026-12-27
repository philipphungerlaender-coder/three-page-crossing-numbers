import BookCrossing.Stable.Strict
import BookCrossing.Stable.SmallData
/-!
# The second certificate

An inequality for all drawings with at most as many crossings as the construction, with much smaller tables than the first certificate.
It is only positive on patterns that are not normal, but it may be negative on patterns that are already known to be rare.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

def stab1 (w : Bool) : List (List (List (List Nat))) := bif w then stab1b else stab1a

section
variable {ι κ : Type}
def R1 (x : ι → Nat) (y : κ → Nat) (c : ι → κ → Nat) (w o : Bool) (i0 i1 i2 : ι) (j0 j1 j2 j3 : κ) : Int :=
  t1 (stab1 w) o (x i0) (x i1) (bif w then y j0 else x i2) (bif w then x i2 else y j0) (y j1) (c i0 j0) (c i0 j1) (c i1 j0) (c i1 j1) (c i2 j0) (c i2 j1)
    (y j2) (c i0 j2) (c i1 j2) (c i2 j2) (y j3) (c i0 j3) (c i1 j3) (c i2 j3)
def R2 (x : ι → Nat) (y : κ → Nat) (c : ι → κ → Nat) (o : Bool) (i0 i1 i2 : ι) (j0 j1 j2 j3 : κ) : Int :=
  t2 stab2 o (x i0) (y j0) (y j1) (y j2) (y j3) (c i0 j0) (c i0 j1) (c i0 j2) (c i0 j3) (x i1) (c i1 j0) (c i1 j1) (c i1 j2) (c i1 j3) (x i2) (c i2 j0) (c i2 j1) (c i2 j2) (c i2 j3)
/-- the terms with `k` crossings -/
def Gk (k : Int) (x : ι → Nat) (y : κ → Nat) (c : ι → κ → Nat) (i0 i1 i2 : ι) (j0 j1 j2 j3 : κ) : Int :=
  sA * k - sB - bs (fun w => bs fun o => R1 x y c w o i0 i1 i2 j0 j1 j2 j3) - bs (fun o => R2 x y c o i0 i1 i2 j0 j1 j2 j3)
def Gs (x : ι → Nat) (y : κ → Nat) (c : ι → κ → Nat) (i0 i1 i2 : ι) (j0 j1 j2 j3 : κ) : Int := Gk (T0 x y c i0 i1 j0 j1) x y c i0 i1 i2 j0 j1 j2 j3
/-- sum over all orders -/
def Hs (x : ι → Nat) (y : κ → Nat) (c : ι → κ → Nat) (i0 i1 i2 : ι) (j0 j1 j2 j3 : κ) : Int :=
  sym3 (fun i0 i1 i2 => sym4 (Gs x y c i0 i1 i2) j0 j1 j2 j3) i0 i1 i2
end

/-! ## Sums of squares -/
section
variable {ι κ : Type} (x : ι → Nat) (y : κ → Nat) (c : ι → κ → Nat) (I : List ι) (J : List κ)
theorem R1_sum (w o : Bool) (i0 i1 i2 : ι) (j0 j1 : κ) : 0 ≤ lsum (fun j2 => lsum (fun j3 => R1 x y c w o i0 i1 i2 j0 j1 j2 j3) J) J := by
  unfold R1 t1
  generalize (bif w then y j0 else x i2) = r2
  generalize (bif w then x i2 else y j0) = r3
  cases srt o (x i0) (x i1) r2 r3 (y j1)
  · simp only [Bool.cond_false, lsum_const]; simp
  · simp only [Bool.cond_true, lsum_add]
    exact Int.add_nonneg (gram _ (fun R j => v3 _ (ent R (gap5 o (x i0) (x i1) r2 r3 (y j1) (y j))) (c i0 j) (c i1 j) (c i2 j)) J)
      (gram _ (fun R j => v3 _ (ent R (gap5 o (x i0) (x i1) r2 r3 (y j1) (y j))) (c i0 j) (c i1 j) (c i2 j)) J)
theorem R1_nonneg (w o : Bool) : 0 ≤ S3 I fun i0 i1 i2 => S4 J (R1 x y c w o i0 i1 i2) :=
  S3_nonneg I fun i0 i1 i2 => lsum_nonneg (fun j0 => lsum_nonneg (fun j1 => R1_sum x y c J w o i0 i1 i2 j0 j1) J) J
theorem R2_sum (o : Bool) (i0 : ι) (j0 j1 j2 j3 : κ) : 0 ≤ lsum (fun i1 => lsum (fun i2 => R2 x y c o i0 i1 i2 j0 j1 j2 j3) I) I := by
  unfold R2 t2
  cases srt o (x i0) (y j0) (y j1) (y j2) (y j3)
  · simp only [Bool.cond_false, lsum_const]; simp
  · simp only [Bool.cond_true, lsum_add]
    exact Int.add_nonneg (gram _ (fun R i => v4 _ (ent R (gap5 o (x i0) (y j0) (y j1) (y j2) (y j3) (x i))) (c i j0) (c i j1) (c i j2) (c i j3)) I)
      (gram _ (fun R i => v4 _ (ent R (gap5 o (x i0) (y j0) (y j1) (y j2) (y j3) (x i))) (c i j0) (c i j1) (c i j2) (c i j3)) I)
theorem R2_nonneg (o : Bool) : 0 ≤ S3 I fun i0 i1 i2 => S4 J (R2 x y c o i0 i1 i2) := by
  rw [S3_S4_comm]
  exact S4_nonneg J fun j0 j1 j2 j3 => lsum_nonneg (fun i0 => R2_sum x y c I o i0 j0 j1 j2 j3) I

/-- the terms with the number of crossings instead of `T0` -/
def GK (i0 i1 i2 : ι) (j0 j1 j2 j3 : κ) : Int := Gk (K x y c i0 i1 j0 j1) x y c i0 i1 i2 j0 j1 j2 j3
theorem GK_sum : S3 I (fun i0 i1 i2 => S4 J fun j0 j1 j2 j3 => sym3 (fun i0 i1 i2 => sym4 (GK x y c i0 i1 i2) j0 j1 j2 j3) i0 i1 i2) ≤
    144 * (sA * (I.length * (J.length * J.length) * KS x y c I J) - sB * ((I.length * I.length * I.length) * (J.length * J.length * J.length * J.length))) := by
  have h1 : (S3 I fun i0 i1 i2 => S4 J fun j0 j1 j2 j3 => sym3 (fun i0 i1 i2 => sym4 (GK x y c i0 i1 i2) j0 j1 j2 j3) i0 i1 i2) = 144 * S3 I fun i0 i1 i2 => S4 J (GK x y c i0 i1 i2) := by
    have e : ∀ i0 i1 i2, S4 J (fun j0 j1 j2 j3 => sym3 (fun i0 i1 i2 => sym4 (GK x y c i0 i1 i2) j0 j1 j2 j3) i0 i1 i2) = sym3 (fun i0 i1 i2 => 24 * S4 J (GK x y c i0 i1 i2)) i0 i1 i2 := by
      intro i0 i1 i2
      rw [S4_sym3_out J (fun i0 i1 i2 => sym4 (GK x y c i0 i1 i2))]
      exact sym3_ext (fun k0 k1 k2 => S4_sym4 J (GK x y c k0 k1 k2)) _ _ _
    rw [S3_ext I e]
    have := S3_sym3 I fun i0 i1 i2 => 24 * S4 J (GK x y c i0 i1 i2)
    rw [S3_smul] at this
    refine this.trans ?_
    omega
  have h2 : S3 I (fun i0 i1 i2 => S4 J (GK x y c i0 i1 i2)) = sA * (I.length * (J.length * J.length) * KS x y c I J) - sB * ((I.length * I.length * I.length) * (J.length * J.length * J.length * J.length))
      - bs (fun w => bs fun o => S3 I fun i0 i1 i2 => S4 J (R1 x y c w o i0 i1 i2)) - bs (fun o => S3 I fun i0 i1 i2 => S4 J (R2 x y c o i0 i1 i2)) := by
    have e : ∀ i0 i1 i2, S4 J (GK x y c i0 i1 i2) = sA * S4 J (fun j0 j1 _ _ => K x y c i0 i1 j0 j1) - sB * (J.length * J.length * J.length * J.length) - bs (fun w => bs fun o => S4 J (R1 x y c w o i0 i1 i2))
        - bs (fun o => S4 J (R2 x y c o i0 i1 i2)) := by
      intro i0 i1 i2
      have q1 : S4 J (fun j0 j1 j2 j3 => bs fun w => bs fun o => R1 x y c w o i0 i1 i2 j0 j1 j2 j3) = bs (fun w => bs fun o => S4 J (R1 x y c w o i0 i1 i2)) := by
        rw [S4_bs J fun w j0 j1 j2 j3 => bs fun o => R1 x y c w o i0 i1 i2 j0 j1 j2 j3]
        exact bs_ext fun w => S4_bs J fun o => R1 x y c w o i0 i1 i2
      show S4 J (fun j0 j1 j2 j3 => (sA : Int) * K x y c i0 i1 j0 j1 - sB - bs (fun w => bs fun o => R1 x y c w o i0 i1 i2 j0 j1 j2 j3) - bs (fun o => R2 x y c o i0 i1 i2 j0 j1 j2 j3)) = _
      rw [S4_sub J (fun j0 j1 j2 j3 => _ - _ - _) (fun j0 j1 j2 j3 => bs fun o => R2 x y c o i0 i1 i2 j0 j1 j2 j3),
        S4_sub J (fun j0 j1 j2 j3 => _ - _) (fun j0 j1 j2 j3 => bs fun w => bs fun o => R1 x y c w o i0 i1 i2 j0 j1 j2 j3), S4_sub J (fun j0 j1 _ _ => (sA : Int) * K x y c i0 i1 j0 j1) (fun _ _ _ _ => (sB : Int)),
        S4_smul J (sA : Int) (fun j0 j1 _ _ => K x y c i0 i1 j0 j1), S4_const, q1, S4_bs J fun o => R2 x y c o i0 i1 i2]
    have r1 : S3 I (fun i0 i1 i2 => bs fun w => bs fun o => S4 J (R1 x y c w o i0 i1 i2)) = bs fun w => bs fun o => S3 I fun i0 i1 i2 => S4 J (R1 x y c w o i0 i1 i2) := by
      rw [S3_bs I fun w i0 i1 i2 => bs fun o => S4 J (R1 x y c w o i0 i1 i2)]
      exact bs_ext fun w => S3_bs I fun o i0 i1 i2 => S4 J (R1 x y c w o i0 i1 i2)
    rw [S3_ext I e, S3_sub I (fun i0 i1 i2 => _ - _ - _), S3_sub I (fun i0 i1 i2 => _ - _), S3_sub I (fun i0 i1 i2 => (sA : Int) * _), S3_smul I (sA : Int), K_sum, S3_const, r1, S3_bs I fun o i0 i1 i2 => S4 J (R2 x y c o i0 i1 i2)]
    have h4 : (sB : Int) * (J.length * J.length * J.length * J.length) * (I.length * I.length * I.length) = sB * ((I.length * I.length * I.length) * (J.length * J.length * J.length * J.length)) := by
      rw [Int.mul_assoc, Int.mul_comm ((J.length : Int) * J.length * J.length * J.length)]
    rw [h4]
  have t1 := bs_nonneg fun w => bs_nonneg fun o => R1_nonneg x y c I J w o
  have t2 := bs_nonneg fun o => R2_nonneg x y c I J o
  omega
end

/-! ## Bounds -/
theorem stab1_len : ∀ w, (stab1 w).all (len 32) = true := by decide +kernel
theorem stab2_len : len 32 stab2 = true := by decide +kernel
theorem stab1_len' (w : Bool) (i j : Nat) : (gl [] (gl [] (stab1 w) i) j).length ≤ 32 := by
  have h : len 32 (gl [] (stab1 w) i) = true :=
    gl_all (fun A => len 32 A = true) [] rfl (stab1 w) _ fun A hA => List.all_eq_true.1 (stab1_len w) A hA
  exact gl_len h _
section
variable {ι κ : Type} (x : ι → Nat) (y : κ → Nat) (c : ι → κ → Nat)
theorem R1_le (w o : Bool) (i0 i1 i2 : ι) (j0 j1 j2 j3 : κ) : R1 x y c w o i0 i1 i2 j0 j1 j2 j3 ≤ 68719476736 := by
  unfold R1 t1
  cases srt o (x i0) (x i1) (bif w then y j0 else x i2) (bif w then x i2 else y j0) (y j1)
  · rw [Bool.cond_false]; decide
  · rw [Bool.cond_true]
    refine Int.le_trans (Int.add_le_add (sq3_bound (m := 32) (stab1_len' w _ _) _ _ _ _ _ _ _ _ _).2 (sq3_bound (m := 32) ?_ _ _ _ _ _ _ _ _ _).2) (by decide)
    unfold sel
    cases eqp (c i0 j0) [c i0 j1, c i1 j0, c i1 j1, c i2 j0, c i2 j1]
    · exact Nat.zero_le _
    · exact stab1_len' w _ _
theorem R2_le (o : Bool) (i0 i1 i2 : ι) (j0 j1 j2 j3 : κ) : R2 x y c o i0 i1 i2 j0 j1 j2 j3 ≤ 68719476736 := by
  unfold R2 t2
  cases srt o (x i0) (y j0) (y j1) (y j2) (y j3)
  · rw [Bool.cond_false]; decide
  · rw [Bool.cond_true]
    refine Int.le_trans (Int.add_le_add (sq4_bound (m := 32) (gl_len stab2_len _) _ _ _ _ _ _ _ _ _ _ _).2 (sq4_bound (m := 32) ?_ _ _ _ _ _ _ _ _ _ _ _).2) (by decide)
    unfold sel
    cases eqp (c i0 j0) [c i0 j1, c i0 j2, c i0 j3]
    · exact Nat.zero_le _
    · exact gl_len stab2_len _
theorem GK_ge (i0 i1 i2 : ι) (j0 j1 j2 j3 : κ) : -500000000000 ≤ GK x y c i0 i1 i2 j0 j1 j2 j3 := by
  have h1 := fun w o => R1_le x y c w o i0 i1 i2 j0 j1 j2 j3
  have h2 := fun o => R2_le x y c o i0 i1 i2 j0 j1 j2 j3
  have a1 := h1 false false
  have a2 := h1 false true
  have a3 := h1 true false
  have a4 := h1 true true
  have b1 := h2 false
  have b2 := h2 true
  have hk := (K_bound x y c i0 i1 j0 j1).1
  have hA : (sA : Int) = 864 := rfl
  have hB : (sB : Int) = 48 := rfl
  simp only [GK, Gk, bs]
  rw [hA, hB]
  omega
theorem sym3_ge {α : Type} {f : α → α → α → Int} {r : Int} (h : ∀ u v w, r ≤ f u v w) (a b d : α) : 6 * r ≤ sym3 f a b d := by
  have h1 := sym3_mono (f := fun _ _ _ => r) h a b d
  rwa [sym3_const] at h1
theorem sym4_ge {α : Type} {f : α → α → α → α → Int} {r : Int} (h : ∀ u v w z, r ≤ f u v w z) (a b d e : α) : 24 * r ≤ sym4 f a b d e := by
  have h1 := sym4_mono (f := fun _ _ _ _ => r) h a b d e
  rwa [sym4_const] at h1
end

/-- the sum of the terms with the number of crossings -/
def KK (C : Cf) : Int := sym3 (fun i0 i1 i2 => sym4 (GK C.x C.y C.c i0 i1 i2) 0 1 2 3) 0 1 2
theorem KK_ge (C : Cf) : -72000000000000 ≤ KK C := by
  have h := sym3_ge (fun i0 i1 i2 => sym4_ge (GK_ge C.x C.y C.c i0 i1 i2) 0 1 2 3) 0 1 2
  unfold KK; omega
theorem KK_sum {N m n : Nat} (D : BookDrawing m n 3) (hD : Sparse N D) : (N : Int) * SS D KK ≤ 6912 * tot m n := by
  have h1 := GK_sum D.a D.b (fun i j => (D.page i j).val) (List.finRange m) (List.finRange n)
  have h2 : KS D.a D.b (fun i j => (D.page i j).val) (List.finRange m) (List.finRange n) = 2 * (crossings D : Int) := two_crossings D
  have h5 : (36 : Int) * N * crossings D ≤ (N + 1) * (m * m * (n * n)) := by exact_mod_cast hD
  refine Int.le_trans (Int.mul_le_mul_of_nonneg_left (show SS D KK ≤ _ from h1) (Int.natCast_nonneg N)) ?_
  have eT : tot m n = (m : Int) * m * m * ((n : Int) * n * n * n) := rfl
  rw [h2, List.length_finRange, List.length_finRange, eT]
  have hA : (sA : Int) = 864 := rfl
  have hB : (sB : Int) = 48 := rfl
  rw [hA, hB]
  have hm' : (0 : Int) ≤ m := Int.natCast_nonneg _
  have hn' : (0 : Int) ≤ n := Int.natCast_nonneg _
  generalize (crossings D : Int) = z at *
  generalize (m : Int) = a at *
  generalize (n : Int) = b at *
  generalize (N : Int) = q at *
  have k2 := Int.mul_le_mul_of_nonneg_left h5 (show 0 ≤ a * (b * b) from Int.mul_nonneg hm' (Int.mul_nonneg hn' hn'))
  have e2 : a * (b * b) * (36 * q * z) = 36 * (q * (a * (b * b) * z)) := by grind
  have e3 : a * (b * b) * ((q + 1) * (a * a * (b * b))) = q * (a * a * a * (b * b * b * b)) + a * a * a * (b * b * b * b) := by grind
  have e4 : q * (144 * (864 * (a * (b * b) * (2 * z)) - 48 * (a * a * a * (b * b * b * b)))) = 248832 * (q * (a * (b * b) * z)) - 6912 * (q * (a * a * a * (b * b * b * b))) := by grind
  rw [e2, e3] at k2
  rw [e4]
  omega
/-- the value of the second certificate -/
def Hv (C : Cf) : Int := Hs C.x C.y C.c 0 1 2 0 1 2 3
theorem Hv_le {C : Cf} (hg : Good C) (hd : Dist C) : Hv C ≤ KK C := by
  have hx : ∀ {u v : Nat}, (u = 0 ∨ u = 1 ∨ u = 2) → (v = 0 ∨ v = 1 ∨ v = 2) → u ≠ v → C.x u ≠ C.x v := by
    intro u v hu hv huv
    have h1 : C.x 0 ≠ C.x 1 := hd.1.1
    have h2 : C.x 0 ≠ C.x 2 := hd.1.2.1
    have h3 : C.x 1 ≠ C.x 2 := hd.1.2.2
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> first | exact absurd rfl huv | assumption | (intro e; exact absurd e.symm (by assumption))
  have hy : ∀ {u v : Nat}, (u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3) → (v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3) → u ≠ v → C.y u ≠ C.y v := by
    intro u v hu hv huv
    have h1 : C.y 0 ≠ C.y 1 := hd.2.1.1
    have h2 : C.y 0 ≠ C.y 2 := hd.2.1.2.1
    have h3 : C.y 1 ≠ C.y 2 := hd.2.1.2.2
    have h4 : C.y 0 ≠ C.y 3 := hd.2.2.1
    have h5 : C.y 1 ≠ C.y 3 := hd.2.2.2.1
    have h6 : C.y 2 ≠ C.y 3 := hd.2.2.2.2
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;> first | exact absurd rfl huv | assumption | (intro e; exact absurd e.symm (by assumption))
  have key : ∀ i0 i1 i2 j0 j1 j2 j3 : Nat, C.x i0 ≠ C.x i1 → C.y j0 ≠ C.y j1 → Gs C.x C.y C.c i0 i1 i2 j0 j1 j2 j3 ≤ GK C.x C.y C.c i0 i1 i2 j0 j1 j2 j3 := by
    intro i0 i1 i2 j0 j1 j2 j3 h1 h2
    have h : T0 C.x C.y C.c i0 i1 j0 j1 ≤ K C.x C.y C.c i0 i1 j0 j1 :=
      t0_le (C.x i0) (C.y j0) (C.x i1) (C.y j1) (C.c i0 j0) (C.c i1 j1) h1 h2 (hg.2 _ _) (hg.2 _ _) (hg.2 _ _) (hg.2 _ _)
    have h3 := Int.mul_le_mul_of_nonneg_left h (Int.natCast_nonneg sA)
    unfold Gs GK Gk; omega
  have x01 := hx (u := 0) (v := 1) (by simp) (by simp) (by decide)
  have x02 := hx (u := 0) (v := 2) (by simp) (by simp) (by decide)
  have x10 := hx (u := 1) (v := 0) (by simp) (by simp) (by decide)
  have x12 := hx (u := 1) (v := 2) (by simp) (by simp) (by decide)
  have x20 := hx (u := 2) (v := 0) (by simp) (by simp) (by decide)
  have x21 := hx (u := 2) (v := 1) (by simp) (by simp) (by decide)
  have y01 := hy (u := 0) (v := 1) (by simp) (by simp) (by decide)
  have y02 := hy (u := 0) (v := 2) (by simp) (by simp) (by decide)
  have y03 := hy (u := 0) (v := 3) (by simp) (by simp) (by decide)
  have y10 := hy (u := 1) (v := 0) (by simp) (by simp) (by decide)
  have y12 := hy (u := 1) (v := 2) (by simp) (by simp) (by decide)
  have y13 := hy (u := 1) (v := 3) (by simp) (by simp) (by decide)
  have y20 := hy (u := 2) (v := 0) (by simp) (by simp) (by decide)
  have y21 := hy (u := 2) (v := 1) (by simp) (by simp) (by decide)
  have y23 := hy (u := 2) (v := 3) (by simp) (by simp) (by decide)
  have y30 := hy (u := 3) (v := 0) (by simp) (by simp) (by decide)
  have y31 := hy (u := 3) (v := 1) (by simp) (by simp) (by decide)
  have y32 := hy (u := 3) (v := 2) (by simp) (by simp) (by decide)
  have inner : ∀ i0 i1 i2 : Nat, C.x i0 ≠ C.x i1 → sym4 (Gs C.x C.y C.c i0 i1 i2) 0 1 2 3 ≤ sym4 (GK C.x C.y C.c i0 i1 i2) 0 1 2 3 := by
    intro i0 i1 i2 h
    simp only [sym4, sym3]
    have a1 := key i0 i1 i2 0 1 2 3 h y01
    have a2 := key i0 i1 i2 0 1 3 2 h y01
    have a3 := key i0 i1 i2 0 2 1 3 h y02
    have a4 := key i0 i1 i2 0 2 3 1 h y02
    have a5 := key i0 i1 i2 0 3 1 2 h y03
    have a6 := key i0 i1 i2 0 3 2 1 h y03
    have b1 := key i0 i1 i2 1 0 2 3 h y10
    have b2 := key i0 i1 i2 1 0 3 2 h y10
    have b3 := key i0 i1 i2 1 2 0 3 h y12
    have b4 := key i0 i1 i2 1 2 3 0 h y12
    have b5 := key i0 i1 i2 1 3 0 2 h y13
    have b6 := key i0 i1 i2 1 3 2 0 h y13
    have c1 := key i0 i1 i2 2 0 1 3 h y20
    have c2 := key i0 i1 i2 2 0 3 1 h y20
    have c3 := key i0 i1 i2 2 1 0 3 h y21
    have c4 := key i0 i1 i2 2 1 3 0 h y21
    have c5 := key i0 i1 i2 2 3 0 1 h y23
    have c6 := key i0 i1 i2 2 3 1 0 h y23
    have d1 := key i0 i1 i2 3 0 1 2 h y30
    have d2 := key i0 i1 i2 3 0 2 1 h y30
    have d3 := key i0 i1 i2 3 1 0 2 h y31
    have d4 := key i0 i1 i2 3 1 2 0 h y31
    have d5 := key i0 i1 i2 3 2 0 1 h y32
    have d6 := key i0 i1 i2 3 2 1 0 h y32
    omega
  have e1 := inner 0 1 2 x01
  have e2 := inner 0 2 1 x02
  have e3 := inner 1 0 2 x10
  have e4 := inner 1 2 0 x12
  have e5 := inner 2 0 1 x20
  have e6 := inner 2 1 0 x21
  unfold Hv Hs KK
  simp only [sym3]
  omega
/-- If the second certificate is rarely negative, then it is rarely positive. -/
theorem rare_positive (h : Rare fun C => Dist C ∧ Hv C < 0) : Rare fun C => Dist C ∧ 1 ≤ Hv C := by
  intro K
  obtain ⟨N, hN⟩ := (h.or rare_equal) (2 * K * 72000000000000)
  refine ⟨N + 13824 * K + 1, fun m n hm hn D hD => ?_⟩
  have h1 := hN m n (by omega) (by omega) D (hD.mono (by omega))
  -- the sum of the terms is small
  have h2 : 2 * ((K : Int) * SS D KK) ≤ tot m n := by
    have k := KK_sum D hD
    generalize hM : N + 13824 * K + 1 = M at *
    have k1 := Int.mul_le_mul_of_nonneg_left k (Int.natCast_nonneg K)
    have k2 := Int.mul_le_mul_of_nonneg_right (show 13824 * (K : Int) ≤ M by omega) (tot_nonneg m n)
    refine Int.le_of_mul_le_mul_left (a := M) ?_ (by omega)
    have e1 : (K : Int) * (M * SS D KK) = M * (K * SS D KK) := Int.mul_left_comm _ _ _
    have e2 : (K : Int) * (6912 * tot m n) = 6912 * (K * tot m n) := Int.mul_left_comm _ _ _
    have e3 : (M : Int) * (2 * (K * SS D KK)) = 2 * (M * (K * SS D KK)) := Int.mul_left_comm _ _ _
    rw [e1, e2] at k1
    rw [Int.mul_assoc] at k2
    rw [e3]; omega
  have h3 : cnt D (fun C => Dist C ∧ 1 ≤ Hv C) ≤ SS D fun C => KK C + 72000000000000 * ind ((Dist C ∧ Hv C < 0) ∨ ¬ Dist C) := by
    refine SS_mono D fun i j => ?_
    have hg := pull_good D i j
    have g1 := KK_ge (pull D i j)
    by_cases hd : Dist (pull D i j)
    · have g2 := Hv_le hg hd
      by_cases hv : Hv (pull D i j) < 0
      · rw [ind_false fun k => by have := k.2; omega, ind_true (Or.inl ⟨hd, hv⟩)]; omega
      · have g3 := ind_bound ((fun C => Dist C ∧ 1 ≤ Hv C) (pull D i j))
        rw [ind_false (p := (Dist (pull D i j) ∧ Hv (pull D i j) < 0) ∨ ¬ Dist (pull D i j)) fun k => k.elim (fun k => hv k.2) fun k => k hd]
        by_cases hp : 1 ≤ Hv (pull D i j)
        · omega
        · rw [ind_false fun k => hp k.2]; omega
    · rw [ind_false fun k => hd k.1, ind_true (Or.inr hd)]; omega
  rw [SS_add, SS_smul] at h3
  have h4 : SS D (fun C => ind ((Dist C ∧ Hv C < 0) ∨ ¬ Dist C)) = cnt D fun C => (Dist C ∧ Hv C < 0) ∨ ¬ Dist C := rfl
  rw [h4] at h3
  have h5 := Int.mul_le_mul_of_nonneg_left h3 (Int.natCast_nonneg K)
  have e : ((2 * K * 72000000000000 : Nat) : Int) * cnt D (fun C => (Dist C ∧ Hv C < 0) ∨ ¬ Dist C) = 2 * ((K : Int) * (72000000000000 * cnt D fun C => (Dist C ∧ Hv C < 0) ∨ ¬ Dist C)) := by
    rw [Int.natCast_mul, Int.natCast_mul, Int.mul_assoc, Int.mul_assoc]; rfl
  rw [e] at h1
  rw [Int.mul_add] at h5
  omega
end BookCrossing.Stable
