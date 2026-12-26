import BookCrossing.Any.Bounds
/-!
# Step 5 for all `m` and `n`
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

/-- the first factor in the number of crossings of the construction -/
theorem floor_any {m a : Nat} (hm : m ≤ 3 * a) (hm2 : 3 * a ≤ m + 2) (h0 : 1 ≤ m) : 2 * (((m - 1) * (m - 2) / 6 : Nat) : Int) ≤ tri a (3 * a - m) := by
  have h1 : 6 * ((m - 1) * (m - 2) / 6) ≤ (m - 1) * (m - 2) := Nat.mul_div_le _ _
  generalize (m - 1) * (m - 2) / 6 = x at *
  obtain ⟨d, rfl⟩ : ∃ d, a = d + 1 := ⟨a - 1, by omega⟩
  have h2 : ((d + 1 : Nat) : Int) = d + 1 := by omega
  rw [h2]
  unfold tri
  rcases (by omega : m = 3 * d + 3 ∨ m = 3 * d + 2 ∨ m = 3 * d + 1) with rfl | rfl | rfl
  · rw [(by omega : 3 * d + 3 - 1 = 3 * d + 2), (by omega : 3 * d + 3 - 2 = 3 * d + 1)] at h1
    have h3 : (6 * x : Int) ≤ (3 * d + 2) * (3 * d + 1) := by exact_mod_cast h1
    have e : ((3 * d + 3 : Nat) : Int) = 3 * d + 3 := by omega
    rw [e]; grind
  · rw [(by omega : 3 * d + 2 - 1 = 3 * d + 1), (by omega : 3 * d + 2 - 2 = 3 * d)] at h1
    have h3 : (6 * x : Int) ≤ (3 * d + 1) * (3 * d) := by exact_mod_cast h1
    have e : ((3 * d + 2 : Nat) : Int) = 3 * d + 2 := by omega
    rw [e]; grind
  · rw [(by omega : 3 * d + 1 - 1 = 3 * d)] at h1
    have e : ((3 * d + 1 : Nat) : Int) = 3 * d + 1 := by omega
    rw [e]
    by_cases k : d = 0
    · subst k; omega
    · obtain ⟨g, rfl⟩ : ∃ g, d = g + 1 := ⟨d - 1, by omega⟩
      rw [(by omega : 3 * (g + 1) + 1 - 2 = 3 * g + 2)] at h1
      have h3 : (6 * x : Int) ≤ (3 * (g + 1)) * (3 * g + 2) := by exact_mod_cast h1
      have e2 : ((g + 1 : Nat) : Int) = g + 1 := by omega
      rw [e2]; grind

section
variable {m n L a b : Nat} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat}
/-- If `m` is divisible by 3 and `n ≥ 20 m`, there are at least as many crossings as in the construction. -/
theorem NearAny.exact (h : NearAny L a b D sb sa) (hL : 1000000 ≤ L) (hm : m = 3 * a) (hn : n ≤ 3 * b) (hn2 : 3 * b ≤ n + 2) (ha : 1000 ≤ a) (hb : 20 * a ≤ b) :
    (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) ≤ crossings D := by
  have hL' : 1000 ≤ L := by omega
  have x := h.up_a hL'
  have y := h.up_b hL'
  have e := sqd_le h.ga_lt (b := a) (by omega : m ≤ 3 * a)
  have f := sqd_le (gb_lt sb) hn
  have z : (3 * a - m : Int) = 0 := by omega
  have hR : 12 * ((sqd (ga sa) a - (3 * a - m)) * (sqd (gb sb) b - (3 * b - n))) ≤ a * excess (gb sb) b * (a * excess (gb sb) b) + b * excess (ga sa) a * (b * excess (ga sa) a) + 12 * 0 := by
    rw [z] at e ⊢
    generalize excess (ga sa) a = X at *
    generalize excess (gb sb) b = Y at *
    have g1 : (sqd (ga sa) a - 0) * (sqd (gb sb) b - (3 * b - n)) ≤ 3 * (X * X) * (3 * ((Y + (3 * b - n)) * (Y + (3 * b - n)))) :=
      Int.mul_le_mul (by have := e.2; rw [Int.add_zero] at this; omega) (by omega) f.1 (by have := mul_self_nonneg X; omega)
    have g2 : (50 * (Y + (3 * b - n))) * (50 * (Y + (3 * b - n))) ≤ (b : Int) * b := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
    have g3 := Int.mul_le_mul_of_nonneg_left g2 (mul_self_nonneg X)
    have g4 := mul_self_nonneg (a * Y)
    have g5 := mul_self_nonneg (b * X)
    grind
  have k := h.main hL (by omega) hn (by omega) hn2 ha (by omega) hR
  have w1 := wt_ge (Rb := LB D sb) (Ra := LA D sa) a b (OL (gb sb) (ga sa) (off D sb sa))
  have w2 := wt_ge (Rb := fun x y => LB D sb y x) (Ra := fun x y => LA D sa y x) a b (OR (gb sb) (ga sa) (off D sb sa))
  have w : b * MM D sb sa ≤ WW a b D sb sa := by rw [MM_any, Int.mul_add]; unfold WW; omega
  have M0 : 0 ≤ MM D sb sa := su_nonneg fun _ => su_nonneg fun _ => bi_nonneg _
  have r : rest m n a b ≤ 18 * a := by
    unfold rest
    rw [z, Int.mul_zero, Int.add_zero]
    have := Int.mul_nonneg (by omega : 0 ≤ (a : Int)) (by omega : 0 ≤ 2 - (3 * b - n : Int))
    grind
  have r2 := Int.mul_le_mul_of_nonneg_right r M0
  have r3 : 0 ≤ (b - 20 * a) * MM D sb sa := Int.mul_nonneg (by omega) M0
  have r4 : 10 * (rest m n a b * MM D sb sa) ≤ 9 * WW a b D sb sa := by grind
  have u := floor_any (a := a) (by omega : m ≤ 3 * a) (by omega) (by omega)
  have v := floor_any hn hn2 (by omega)
  generalize (m - 1) * (m - 2) / 6 = P at u ⊢
  generalize (n - 1) * (n - 2) / 6 = Q at v ⊢
  have q := Int.mul_le_mul u v (by omega) (Int.le_trans (by omega) u)
  have q2 : (2 * P * (2 * Q) : Int) = 4 * (P * Q) := by grind
  have q3 : (P * Q : Int) ≤ crossings D := by omega
  exact_mod_cast q3

theorem cube_le {x y : Int} (h0 : 0 ≤ x) (h : x ≤ y) : x * x * x ≤ y * y * y :=
  Int.mul_le_mul (Int.mul_le_mul h h h0 (by omega)) h h0 (Int.mul_nonneg (by omega) (by omega))
/-- For all `m` and `n`, the number of crossings is at most a little smaller than in the construction. -/
theorem NearAny.general (h : NearAny L a b D sb sa) (hL : 1000000 ≤ L) (hm : m ≤ 3 * a) (hm2 : 3 * a ≤ m + 2) (hn : n ≤ 3 * b) (hn2 : 3 * b ≤ n + 2) (ha : 1000 ≤ a) (hb : 1000 ≤ b) :
    (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) * (m * n) ≤ crossings D * (m * n) + 4000 * ((m + n) * (m + n) * (m + n)) := by
  have hL' : 1000 ≤ L := by omega
  have x := h.up_a hL'
  have y := h.up_b hL'
  have e := sqd_le h.ga_lt hm
  have f := sqd_le (gb_lt sb) hn
  have d0 : 0 ≤ (3 * a - m : Int) ∧ (3 * a - m : Int) ≤ 2 := by omega
  have d1 : 0 ≤ (3 * b - n : Int) ∧ (3 * b - n : Int) ≤ 2 := by omega
  have hR : 12 * ((sqd (ga sa) a - (3 * a - m)) * (sqd (gb sb) b - (3 * b - n))) ≤ a * excess (gb sb) b * (a * excess (gb sb) b) + b * excess (ga sa) a * (b * excess (ga sa) a) + 12 * 576 := by
    generalize excess (ga sa) a = X at *
    generalize excess (gb sb) b = Y at *
    generalize (3 * a - m : Int) = d at *
    generalize (3 * b - n : Int) = d' at *
    have t1 : (X + d) * (X + d) ≤ 2 * (X * X) + 8 := by
      have := mul_self_nonneg (X - d)
      have := Int.mul_nonneg (by omega : 0 ≤ 2 - d) (by omega : 0 ≤ 2 + d); grind
    have t2 : (Y + d') * (Y + d') ≤ 2 * (Y * Y) + 8 := by
      have := mul_self_nonneg (Y - d')
      have := Int.mul_nonneg (by omega : 0 ≤ 2 - d') (by omega : 0 ≤ 2 + d'); grind
    have xx := mul_self_nonneg X
    have yy := mul_self_nonneg Y
    have g1 : (sqd (ga sa) a - d) * (sqd (gb sb) b - d') ≤ 3 * (2 * (X * X) + 8) * (3 * (2 * (Y * Y) + 8)) := Int.mul_le_mul (by omega) (by omega) f.1 (by omega)
    have g2 : 100 * Y * (100 * Y) ≤ (b : Int) * b := Int.mul_le_mul y.2 y.2 (by omega) (by omega)
    have g3 := Int.mul_le_mul_of_nonneg_left g2 xx
    have g4 : (1000 : Int) * 1000 ≤ (a : Int) * a := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
    have g5 := Int.mul_le_mul_of_nonneg_right g4 yy
    have g6 : (1000 : Int) * 1000 ≤ (b : Int) * b := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
    have g7 := Int.mul_le_mul_of_nonneg_right g6 xx
    have g8 := Int.mul_nonneg xx yy
    grind
  have k := h.main hL hm hn hm2 hn2 ha hb hR
  have ob := ord_b (D := D) h.rb
  have oa := ord_a (D := D) h.ra
  have K0 : 0 ≤ rest m n a b := by
    have := Int.mul_nonneg (by omega : 0 ≤ (a : Int)) d1.1
    have := Int.mul_nonneg (by omega : 0 ≤ (b : Int)) d0.1
    unfold rest; omega
  have K1 : rest m n a b ≤ 18 * (a + b) := by
    have := Int.mul_nonneg (by omega : 0 ≤ (a : Int)) (by omega : 0 ≤ 2 - (3 * b - n : Int))
    have := Int.mul_nonneg (by omega : 0 ≤ (b : Int)) (by omega : 0 ≤ 2 - (3 * a - m : Int))
    unfold rest; grind
  have t1 := type_error ob oa (gb_lt sb) (OL (gb sb) (ga sa) (off D sb sa)) (fun j => pl j 1) (fun q p r => ol_iff r) a b K0
  have t2 := type_error ob.rev oa.rev (gb_lt sb) (OR (gb sb) (ga sa) (off D sb sa)) (fun j => pl j 1) (fun q p r => or_iff r) a b K0
  have K3 := cube_le K0 K1
  have ab0 := Int.mul_nonneg (by omega : 0 ≤ (a : Int)) (by omega : 0 ≤ (b : Int))
  have k2 := Int.mul_le_mul_of_nonneg_left k ab0
  rw [MM_any] at k2
  unfold WW at k2
  have u := floor_any hm hm2 (by omega)
  have v := floor_any hn hn2 (by omega)
  generalize (m - 1) * (m - 2) / 6 = P at u ⊢
  generalize (n - 1) * (n - 2) / 6 = Q at v ⊢
  have q := Int.mul_le_mul u v (by omega) (Int.le_trans (by omega) u)
  have q1 := Int.mul_le_mul_of_nonneg_left q ab0
  generalize rest m n a b = K at *
  -- the loss in terms of `a` and `b`
  have main : (a : Int) * b * (P * Q - crossings D) ≤ 11664 * (((a : Int) + b) * (a + b) * (a + b)) + 144 * (a * b) := by
    clear k hR e f u v q
    grind
  -- the loss in terms of `m` and `n`
  have s1 : 1296 * ((a : Int) * b) ≤ ((a : Int) + b) * (a + b) * (a + b) := by
    have h1 := mul_self_nonneg ((a : Int) - b)
    have h2 := Int.mul_nonneg (mul_self_nonneg ((a : Int) + b)) (by omega : 0 ≤ (a : Int) + b - 324)
    grind
  have s2 := cube_le (x := 3000 * ((a : Int) + b)) (y := 1004 * ((m : Int) + n)) (by omega) (by omega)
  have s3 : (m : Int) * n ≤ 9 * (a * b) := by
    have := Int.mul_le_mul (by omega : (m : Int) ≤ 3 * a) (by omega : (n : Int) ≤ 3 * b) (by omega) (by omega)
    grind
  have T0 : 0 ≤ ((m : Int) + n) * (m + n) * (m + n) := Int.mul_nonneg (mul_self_nonneg _) (by omega)
  have fin : (P * Q - crossings D : Int) * (m * n) ≤ 4000 * (((m : Int) + n) * (m + n) * (m + n)) := by
    by_cases g : (P * Q - crossings D : Int) ≤ 0
    · have := Int.mul_nonneg (by omega : 0 ≤ -(P * Q - crossings D : Int)) (Int.mul_nonneg (by omega : 0 ≤ (m : Int)) (by omega : 0 ≤ (n : Int)))
      grind
    · have h1 := Int.mul_le_mul_of_nonneg_left s3 (by omega : 0 ≤ (P * Q - crossings D : Int))
      have h2 : (P * Q - crossings D : Int) * (m * n) ≤ 104977 * (((a : Int) + b) * (a + b) * (a + b)) := by grind
      have h3 : 27000000000 * (((a : Int) + b) * (a + b) * (a + b)) ≤ 1012048064 * (((m : Int) + n) * (m + n) * (m + n)) := by grind
      omega
  have res : (P * Q * (m * n) : Int) ≤ crossings D * (m * n) + 4000 * ((m + n) * (m + n) * (m + n)) := by grind
  refine Int.ofNat_le.1 ?_
  simp only [Int.natCast_add, Int.natCast_mul]
  exact res
end
end BookCrossing.Stable
