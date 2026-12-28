import BookCrossing.K8.Small.Low
/-!
# The lower bound for `K_{8,n}`

Let `T` be a list of types. After removing `k` good triples a list `T0` of `n₀` types remains that misses a part of every cluster (`remove`), and the certificates give a lower bound for its number of crossings (`low`).
If every good triple has at least `7 n₀ + 2` crossings with `T0`, then every triple increases the bound by 2. Otherwise there are two cases. Either all types of `T0` belong to the short list of a triple, and then the exact bound holds,
or all of them except for one, and then the bound for these lists is used (`cases`).
-/
namespace BookCrossing.K8
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
open BookCrossing.Finite (B8)

/-- six times the difference between the number of crossings and `7 n (n - 3) / 6` -/
def En (T : List (Ty 8)) : Int := 6 * co T - 7 * ((T.length : Int) * T.length) + 21 * T.length

theorem cases (T : List (Ty 8)) : ∃ (T0 : List (Ty 8)) (k : Nat), Miss T0 ∧ T.length = T0.length + 3 * k ∧ En T0 ≤ En T ∧
    (En T0 + 12 * k ≤ En T ∨ (Finite.r8 T0.length : Int) - 6 ≤ En T ∨ (T0.length ≤ 38 ∧ 1 ≤ k ∧ 6 * (k : Int) - 9 ≤ En T) ∨ (39 ≤ T0.length ∧ En T0 + 6 * k ≤ En T)) := by
  obtain ⟨T0, R, k, p, hR, hI, H⟩ := remove T.length T rfl
  have len : T.length = T0.length + 3 * k := by rw [p.length_eq, List.length_append, hR]
  have step : ∀ g : Nat, (∀ c x, Tri c x → 7 * (T0.length : Int) + g ≤ lsum (fun y => (S3 x y : Int)) T0) → En T0 + 6 * ((k : Int) * g) ≤ En T := by
    intro g hg
    have h1 := H g hg
    have e2 : (T.length : Int) * T.length = T0.length * T0.length + 6 * (k * T0.length) + 9 * (k * k) := by
      rw [len]; simp only [Int.natCast_add, Int.natCast_mul]; grind
    unfold En
    rw [e2, len]
    simp only [Int.natCast_add, Int.natCast_mul]
    omega
  have low7 : ∀ c x, Tri c x → ∀ A : List (Ty 8), 7 * (A.length : Int) ≤ lsum (fun y => (S3 x y : Int)) A := fun c x h A => by
    rw [← lsum_const]; exact lsum_mono fun y _ => by have := h.seven y; omega
  have h0 : En T0 ≤ En T := by
    have h1 := step 0 fun c x h => by have := low7 c x h T0; omega
    simpa using h1
  refine ⟨T0, k, hI, len, h0, ?_⟩
  by_cases far : ∀ c x, Tri c x → 7 * (T0.length : Int) + 2 ≤ lsum (fun y => (S3 x y : Int)) T0
  · left
    have h1 := step 2 fun c x h => far c x h
    omega
  -- a triple with few crossings with `T0`
  obtain ⟨c, x, hx, far⟩ : ∃ c x, Tri c x ∧ lsum (fun y => (S3 x y : Int)) T0 < 7 * (T0.length : Int) + 2 := by
    apply Classical.byContradiction; intro h; apply far; intro c x hx
    apply Classical.byContradiction; intro h'; exact h ⟨c, x, hx, by omega⟩
  by_cases h1 : T0.length = 0
  · right; left
    have h2 : 0 ≤ co T0 := pairs_nonneg (fun _ _ => Int.natCast_nonneg _) T0
    unfold En at h0 ⊢
    rw [h1] at h0 ⊢
    have : (Finite.r8 0 : Int) = 0 := by decide
    rw [this]
    simp only [Int.natCast_zero, Int.mul_zero, Int.sub_zero, Int.add_zero] at h0
    omega
  by_cases sh : ∀ y, y ∈ T0 → Short (words.getD (c % 6) []) x y
  · -- all types are in the short list
    have h3 := low7 c x hx T0
    by_cases h4 : lsum (fun y => (S3 x y : Int)) T0 = 7 * T0.length
    · right; left
      have h5 := bound_short hx T0 sh (by omega) (g := 0) (by omega)
      unfold En at h0 ⊢; omega
    · have h5 := bound_short hx T0 sh (by omega) (g := 1) (by omega)
      by_cases near : ∃ c x, Tri c x ∧ lsum (fun y => (S3 x y : Int)) T0 = 7 * T0.length
      · -- another triple with the least possible number of crossings
        obtain ⟨c', x', hx', h6⟩ := near
        right; left
        have sh' : ∀ y, y ∈ T0 → Short (words.getD (c' % 6) []) x' y := fun y hy => by
          rcases hx'.classes y with h | h | h
          · exact h.2
          all_goals
            exfalso
            obtain ⟨A, pA⟩ := perm_cons hy
            have h7 := low7 c' x' hx' A
            have l := pA.length_eq
            simp only [List.length_cons] at l
            rw [lsum_perm _ pA, l] at h6
            simp only [lsum, Int.natCast_add] at h6
            have : 8 ≤ S3 x' y := by omega
            omega
        have h7 := bound_short hx' T0 sh' (by omega) (g := 0) (by omega)
        unfold En at h0 ⊢; omega
      · by_cases hk : k = 0
        · left; rw [hk]; simpa using h0
        · right; left
          have h6 := step 1 fun c' x' h => by
            have h7 := low7 c' x' h T0
            have h8 : lsum (fun y => (S3 x' y : Int)) T0 ≠ 7 * T0.length := fun e => near ⟨c', x', h, e⟩
            omega
          unfold En at h6 ⊢; omega
  · -- one type is not in the short list
    obtain ⟨z, hz, nz⟩ : ∃ z, z ∈ T0 ∧ ¬Short (words.getD (c % 6) []) x z := by
      apply Classical.byContradiction; intro h; apply sh; intro y hy
      apply Classical.byContradiction; intro h'; exact h ⟨y, hy, h'⟩
    by_cases near : ∃ c x, Tri c x ∧ lsum (fun y => (S3 x y : Int)) T0 = 7 * T0.length
    · obtain ⟨c', x', hx', h6⟩ := near
      right; left
      have sh' : ∀ y, y ∈ T0 → Short (words.getD (c' % 6) []) x' y := fun y hy => by
        rcases hx'.classes y with h | h | h
        · exact h.2
        all_goals
          exfalso
          obtain ⟨A, pA⟩ := perm_cons hy
          have h7 := low7 c' x' hx' A
          have l := pA.length_eq
          simp only [List.length_cons] at l
          rw [lsum_perm _ pA, l] at h6
          simp only [lsum, Int.natCast_add] at h6
          have : 8 ≤ S3 x' y := by omega
          omega
      have h7 := bound_short hx' T0 sh' (by omega) (g := 0) (by omega)
      unfold En at h0 ⊢; omega
    by_cases hk : k = 0
    · left; rw [hk]; simpa using h0
    have h6 := step 1 fun c' x' h => by
      have h7 := low7 c' x' h T0
      have h8 : lsum (fun y => (S3 x' y : Int)) T0 ≠ 7 * T0.length := fun e => near ⟨c', x', h, e⟩
      omega
    by_cases hl : 39 ≤ T0.length
    · right; right; right; exact ⟨hl, by omega⟩
    right; right; left
    obtain ⟨A, pA⟩ := perm_cons hz
    have l := pA.length_eq
    simp only [List.length_cons] at l
    have far' := far
    rw [lsum_perm _ pA, l] at far'
    simp only [lsum, Int.natCast_add] at far'
    have h7 := low7 c x hx A
    have z8 : 8 ≤ S3 x z ∧ ∀ p, p < 3 → ∃ u, u ∈ (XA p).getD (dist (x 0) z) [] ∧ u.c = cd (words.getD (c % 6) []) z := by
      rcases hx.classes z with h | h | h
      · exact absurd h.2 nz
      · exact h
      · omega
    have hA : ∀ y, y ∈ A → Short (words.getD (c % 6) []) x y := fun y hy => by
      rcases hx.classes y with h | h | h
      · exact h.2
      all_goals
        exfalso
        obtain ⟨B, pB⟩ := perm_cons hy
        have h9 := low7 c x hx B
        have l' := pB.length_eq
        simp only [List.length_cons] at l'
        rw [lsum_perm _ pB, l'] at far'
        simp only [lsum, Int.natCast_add] at far'
        have : 8 ≤ S3 x y := by omega
        omega
    have hM : Miss (z :: A) := fun c hc => by
      obtain ⟨p, h1, h2⟩ := hI c hc
      exact ⟨p, h1, fun y hy => h2 y (pA.mem_iff.mpr hy)⟩
    have h9 := bound_one hx z A hM hA z8.2
    refine ⟨by omega, by omega, ?_⟩
    have e1 : co T0 = co (z :: A) := pairs_perm _ (fun x y => by rw [Ty.co_symm]) pA
    have h10 : -9 ≤ En T0 := by
      unfold En
      rw [e1, l]
      generalize co (z :: A) = c0 at *
      have hl' : A.length ≤ 37 := by omega
      have e2 : ((A.length + 1 : Nat) : Int) * ((A.length + 1 : Nat) : Int) = (A.length : Int) * A.length + 2 * A.length + 1 := by simp only [Int.natCast_add]; grind
      rw [e2]
      have e3 : (A.length : Int) * A.length ≤ 37 * A.length := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      have h9 : (7 * ((NK.E : Nat) : Int) - ((NK.b1 : Nat) : Int)) * ((A.length : Int) * A.length - A.length) ≤ 6 * ((NK.E : Nat) : Int) * c0 + ((NK.b2 : Nat) : Int) * A.length + ((NK.K1 : Nat) : Int) := h9
      simp only [NK] at h9
      simp only [Int.natCast_add]
      generalize (A.length : Int) * A.length = q at *
      omega
    omega

/-- The smallest bound for the lists that consist of `k` triples and of `j` other types. -/
theorem table : ∀ j, j < 47 → -70 ≤ LB j ∧ (Finite.r8 j : Int) - 11 ≤ LB j + 12 * (((24 + 2 - j) / 3 : Nat) : Int) := by decide +kernel
theorem lb_all (j : Nat) : -70 ≤ LB j := by
  by_cases hj : j < 47
  · exact (table _ hj).1
  · rw [LB_large (by omega)]; decide

/-- Every 3-page drawing of `K_{8,n}` has at least `(7 n² - 21 n - 70) / 6` crossings. -/
theorem lower_bound (n : Nat) (D : BookDrawing 8 n 3) : 7 * (n * n) ≤ 6 * crossings D + 21 * n + 70 := by
  obtain ⟨T, h1, h2⟩ := exists_types_pairs (by decide) n D
  have h2 : co T ≤ crossings D := h2
  obtain ⟨T0, k, h3, h4, h5, -⟩ := cases T
  have h6 : LB T0.length ≤ En T0 := low T0 h3
  have h7 := lb_all T0.length
  unfold En at h5
  rw [h1] at h5
  have h8 : ((7 * (n * n) : Nat) : Int) ≤ ((6 * crossings D + 21 * n + 70 : Nat) : Int) := by simp only [Int.natCast_mul, Int.natCast_add]; unfold En at h6; omega
  exact Int.ofNat_le.mp h8

/-- For `n ≥ 24` every 3-page drawing of `K_{8,n}` has at least `(7 n² - 21 n - 6 + r) / 6` crossings with `r = 0`, `2`, `8` for `n ≡ 0`, `1`, `2` modulo 3. -/
theorem lower_bound_large (n : Nat) (hn : 24 ≤ n) (D : BookDrawing 8 n 3) : B8 n (crossings D) := by
  obtain ⟨T, h1, h2⟩ := exists_types_pairs (by decide) n D
  have h2 : co T ≤ crossings D := h2
  obtain ⟨T0, k, h3, h4, -, h5⟩ := cases T
  have h6 : LB T0.length ≤ En T0 := low T0 h3
  have r9 : ∀ j, Finite.r8 j ≤ 8 := fun j => by unfold Finite.r8; (repeat' split) <;> omega
  have tb : (Finite.r8 T0.length : Int) - 11 ≤ LB T0.length + 12 * k := by
    by_cases hj : T0.length < 47
    · have h8 := (table _ hj).2
      have h9 : (((24 + 2 - T0.length) / 3 : Nat) : Int) ≤ k := by omega
      omega
    · rw [LB_large (by omega)]
      have := r9 T0.length
      omega
  have h7 : (Finite.r8 T0.length : Int) - 11 ≤ En T := by
    have := r9 T0.length
    rcases h5 with h5 | h5 | ⟨h5, h7, h8⟩ | ⟨h5, h7⟩
    · omega
    · omega
    · omega
    · by_cases hj : T0.length < 47
      · have h8 := (table _ hj).2
        have h9 : (((24 + 2 - T0.length) / 3 : Nat) : Int) = 0 := by omega
        omega
      · rw [LB_large (by omega)] at h6
        omega
  have h8 : Finite.r8 T0.length = Finite.r8 n := by unfold Finite.r8; rw [show n % 3 = T0.length % 3 by omega]
  unfold En at h7
  rw [h1, h8] at h7
  have h9 : n * n % 3 = (n % 3) * (n % 3) % 3 := Nat.mul_mod n n 3
  have h10 : n * n % 2 = n % 2 := by rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [Nat.mul_mod, h]
  have h11 : ((n * n : Nat) : Int) = (n : Int) * n := Int.natCast_mul _ _
  rw [← h11] at h7
  unfold B8
  unfold Finite.r8 at h7 ⊢
  have h12 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  generalize n * n = q at *
  rcases h12 with h12 | h12 | h12 <;> rw [h12] at h7 h9 ⊢ <;> simp at h7 h9 ⊢ <;> omega
theorem table23 : ∀ k, k < 8 → -10 ≤ LB (23 - 3 * k) + 12 * (k : Int) := by decide +kernel
/-- Every 3-page drawing of `K_{8,23}` has at least 535 crossings. -/
theorem lower_bound_23 (D : BookDrawing 8 23 3) : 535 ≤ crossings D := by
  obtain ⟨T, h1, h2⟩ := exists_types_pairs (by decide) 23 D
  have h2 : co T ≤ crossings D := h2
  obtain ⟨T0, k, h3, h4, -, h5⟩ := cases T
  have h6 : LB T0.length ≤ En T0 := low T0 h3
  have h7 : -10 ≤ En T := by
    have h8 := table23 k (by omega)
    rw [show 23 - 3 * k = T0.length by omega] at h8
    rcases h5 with h5 | h5 | ⟨-, h5, h9⟩ | ⟨h5, -⟩ <;> omega
  unfold En at h7
  rw [h1] at h7
  omega
end BookCrossing.K8
