import BookCrossing.Check.Minimal
/-! Conditions of first and second order for lists with the least double sum.

If `T` has the least double sum of `F` among all lists of its length `n`, then all row sums are nearly `S / n`, where `S` is the double sum,
and the matrix `F a b - S / n²` is nearly positive semidefinite on the elements of `T`. The second fact follows by drawing `n` elements of `T` at random with slightly changed weights. -/
namespace BookCrossing
variable {ι : Type} (F : ι → ι → Int)

/-! ### Random lists -/
/-- sum over all ways to put `k` elements of `T` with weights `α` in front of `u` -/
def draw (α : ι → Int) (T : List ι) : Nat → List ι → Int
  | 0, u => dsum F u
  | k + 1, u => lsum (fun t => α t * draw α T k (t :: u)) T

theorem draw_ge {α : ι → Int} {T : List ι} (hα : ∀ t, t ∈ T → 0 ≤ α t) (S : Int) (N : Nat) (hS : ∀ u : List ι, u.length = N → S ≤ dsum F u) :
    ∀ (k : Nat) (u : List ι), u.length + k = N → S * lsum α T ^ k ≤ draw F α T k u
  | 0, u, h => by
    have := hS u (by omega)
    simpa [draw] using this
  | k + 1, u, h => by
    show _ ≤ lsum (fun t => α t * draw F α T k (t :: u)) T
    have h1 : lsum (fun t => α t * (S * lsum α T ^ k)) T ≤ lsum (fun t => α t * draw F α T k (t :: u)) T := by
      apply lsum_mono; intro t ht
      exact Int.mul_le_mul_of_nonneg_left (draw_ge hα S N hS k (t :: u) (by simp only [List.length_cons]; omega)) (hα t ht)
    rw [lsum_smul_right] at h1
    have e : S * lsum α T ^ (k + 1) = lsum α T * (S * lsum α T ^ k) := by rw [Int.pow_succ]; grind
    rw [e]; exact h1

variable (sym : ∀ a b, F a b = F b a)
include sym

theorem dsum_cons (a : ι) (L : List ι) : dsum F (a :: L) = dsum F L + 2 * lsum (F a) L + F a a := by
  have := dsum_insert F sym a [] L
  simpa using this

theorem draw_eq (α : ι → Int) (T : List ι) : ∀ (k : Nat) (u : List ι),
    lsum α T * lsum α T * draw F α T k u = lsum α T ^ k * (lsum α T * lsum α T * dsum F u) + 2 * k * lsum α T ^ k * (lsum α T * lsum (fun x => lsum (fun t => α t * F t x) T) u)
      + k * (k - 1) * lsum α T ^ k * dsum (fun a b => α a * (α b * F a b)) T + k * lsum α T ^ k * (lsum α T * lsum (fun t => α t * F t t) T)
  | 0, u => by simp [draw]
  | k + 1, u => by
    show lsum α T * lsum α T * lsum (fun t => α t * draw F α T k (t :: u)) T = _
    rw [← lsum_smul]
    have h1 : lsum (fun t => lsum α T * lsum α T * (α t * draw F α T k (t :: u))) T = lsum (fun t =>
        (lsum α T ^ k * (lsum α T * lsum α T)) * (α t * lsum (F t) u) * 2 + ((lsum α T ^ k * (lsum α T * lsum α T)) * (α t * F t t) + ((2 * k * lsum α T ^ k * lsum α T) * (α t * lsum (fun s => α s * F s t) T)
          + α t * (lsum α T ^ k * (lsum α T * lsum α T * dsum F u) + 2 * k * lsum α T ^ k * (lsum α T * lsum (fun x => lsum (fun t => α t * F t x) T) u)
            + k * (k - 1) * lsum α T ^ k * dsum (fun a b => α a * (α b * F a b)) T + k * lsum α T ^ k * (lsum α T * lsum (fun t => α t * F t t) T))))) T := by
      apply lsum_ext; intro t
      have h := draw_eq α T k (t :: u)
      rw [dsum_cons F sym] at h
      simp only [lsum] at h
      have e : lsum α T * lsum α T * (α t * draw F α T k (t :: u)) = α t * (lsum α T * lsum α T * draw F α T k (t :: u)) := by grind
      rw [e, h]; grind
    rw [h1, lsum_add, lsum_add, lsum_add, lsum_smul_right, lsum_smul, lsum_smul, lsum_smul, lsum_smul_right]
    have h2 : lsum (fun t => α t * lsum (F t) u) T = lsum (fun x => lsum (fun t => α t * F t x) T) u := by
      rw [lsum_ext (fun t => (lsum_smul (α t) (F t) u).symm), lsum_comm (fun t x => α t * F t x) u T]
    have h3 : lsum (fun t => α t * lsum (fun s => α s * F s t) T) T = dsum (fun a b => α a * (α b * F a b)) T := by
      unfold dsum
      apply lsum_ext; intro t
      rw [← lsum_smul]
      apply lsum_ext; intro s; rw [sym s t]
    rw [h2, h3, Int.pow_succ]
    generalize lsum α T ^ k = p
    generalize lsum α T = A
    simp only [Int.natCast_add, Int.natCast_one]
    grind

/-- the least double sum is at most the mean over random lists -/
theorem IsMin.sample {T : List ι} (hT : IsMin F T) {α : ι → Int} (hα : ∀ t, t ∈ T → 0 ≤ α t) (hA : 0 < lsum α T) :
    dsum F T * (lsum α T * lsum α T) ≤ T.length * (T.length - 1) * dsum (fun a b => α a * (α b * F a b)) T + T.length * (lsum α T * lsum (fun t => α t * F t t) T) := by
  have h1 := draw_ge F hα (dsum F T) T.length (fun u hu => hT u hu) T.length [] (by simp)
  have h2 := draw_eq F sym α T T.length []
  have p : 0 < lsum α T ^ T.length := Int.pow_pos hA
  have h3 := Int.mul_le_mul_of_nonneg_left h1 (Int.le_of_lt (Int.mul_pos hA hA))
  rw [h2] at h3
  simp only [dsum, lsum] at h3
  apply Int.le_of_mul_le_mul_left _ p
  change lsum α T * lsum α T * (dsum F T * lsum α T ^ T.length) ≤ lsum α T ^ T.length * (lsum α T * lsum α T * 0) + 2 * T.length * lsum α T ^ T.length * (lsum α T * 0)
    + T.length * (T.length - 1) * lsum α T ^ T.length * dsum (fun a b => α a * (α b * F a b)) T + T.length * lsum α T ^ T.length * (lsum α T * lsum (fun t => α t * F t t) T) at h3
  generalize lsum α T ^ T.length = q at *
  generalize dsum (fun a b => α a * (α b * F a b)) T = Q at *
  generalize lsum (fun t => α t * F t t) T = D at *
  generalize dsum F T = S at *
  generalize lsum α T = A at *
  generalize (T.length : Int) = n at *
  have e1 : A * A * (S * q) = q * (S * (A * A)) := by grind
  have e2 : q * (A * A * 0) + 2 * n * q * (A * 0) + n * (n - 1) * q * Q + n * q * (A * D) = q * (n * (n - 1) * Q + n * (A * D)) := by grind
  rw [e1, e2] at h3; exact h3

/-! ### The condition of second order -/
omit sym in
theorem mul_abs_le {u v x y : Int} (h1 : -x ≤ u) (h2 : u ≤ x) (h3 : -y ≤ v) (h4 : v ≤ y) : -(x * y) ≤ u * v ∧ u * v ≤ x * y := by
  have p := Int.mul_nonneg (a := x - u) (b := y + v) (by omega) (by omega)
  have q := Int.mul_nonneg (a := x + u) (b := y - v) (by omega) (by omega)
  have p' := Int.mul_nonneg (a := x - u) (b := y - v) (by omega) (by omega)
  have q' := Int.mul_nonneg (a := x + u) (b := y + v) (by omega) (by omega)
  have e1 : (x - u) * (y + v) + (x + u) * (y - v) = 2 * (x * y) - 2 * (u * v) := by grind
  have e2 : (x - u) * (y - v) + (x + u) * (y + v) = 2 * (x * y) + 2 * (u * v) := by grind
  omega
omit sym in
theorem lsum_abs_le {g : ι → Int} {B : Int} {T : List ι} (h : ∀ a, a ∈ T → -B ≤ g a ∧ g a ≤ B) : -(T.length * B) ≤ lsum g T ∧ lsum g T ≤ T.length * B := by
  have h1 := lsum_mono (L := T) (F := fun _ => -B) (G := g) fun a ha => (h a ha).1
  have h2 := lsum_mono (L := T) (F := g) (G := fun _ => B) fun a ha => (h a ha).2
  rw [lsum_const] at h1 h2
  have e1 : -B * (T.length : Int) = -(T.length * B) := by grind
  have e2 : B * (T.length : Int) = T.length * B := by grind
  rw [e1] at h1; rw [e2] at h2; exact ⟨h1, h2⟩

/-- double sum with shifted weights -/
theorem dsum_shift (c : Int) (h : ι → Int) (T : List ι) :
    dsum (fun a b => (c + h a) * ((c + h b) * F a b)) T = c * c * dsum F T + 2 * c * lsum (fun a => h a * lsum (F a) T) T + dsum (fun a b => h a * (h b * F a b)) T := by
  have e : ∀ a b, (c + h a) * ((c + h b) * F a b) = c * c * F a b + (c * (h a * F a b) + (c * (h b * F a b) + h a * (h b * F a b))) := by intro a b; grind
  have e' : (fun a b => (c + h a) * ((c + h b) * F a b)) = fun a b => c * c * F a b + (c * (h a * F a b) + (c * (h b * F a b) + h a * (h b * F a b))) := by funext a b; exact e a b
  rw [e', dsum_add, dsum_add, dsum_add, dsum_smul, dsum_smul, dsum_smul]
  have h1 : dsum (fun a b => h a * F a b) T = lsum (fun a => h a * lsum (F a) T) T := by
    unfold dsum; apply lsum_ext; intro a; rw [lsum_smul]
  have h2 : dsum (fun a b => h b * F a b) T = lsum (fun a => h a * lsum (F a) T) T := by
    unfold dsum
    rw [lsum_comm (fun a b => h b * F a b) T T]
    apply lsum_ext; intro b
    rw [lsum_smul]
    congr 1
    apply lsum_ext; intro a; exact sym a b
  rw [h1, h2]; grind

/-- the matrix `F a b - S / n²` is nearly positive semidefinite on the elements of a minimal list -/
theorem IsMin.second {T : List ι} (nn : ∀ a b, 0 ≤ F a b) (s : Int) (hs : ∀ a, F a a ≤ s) (hs0 : 0 ≤ s) (hT : IsMin F T) {g : ι → Int} {B : Int} (hB : 0 < B)
    (hg : ∀ a, a ∈ T → -B ≤ g a ∧ g a ≤ B) :
    lsum g T * lsum g T * dsum F T - 10 * s * (B * B) * (T.length * T.length * T.length) ≤ T.length * T.length * dsum (fun a b => g a * (g b * F a b)) T := by
  have hn0 : (0 : Int) ≤ T.length := Int.natCast_nonneg _
  by_cases hn : T.length = 0
  · have : T = [] := List.eq_nil_of_length_eq_zero hn
    subst this; simp [dsum, lsum]
  by_cases hn1' : T.length = 1
  · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hn1'
    have p := Int.mul_nonneg hs0 (mul_self_nonneg B)
    simp only [dsum, lsum, List.length_singleton, Int.add_zero, Int.natCast_one, Int.mul_one, Int.one_mul]
    have e : g a * g a * F a a = g a * (g a * F a a) := by grind
    have e2 : 10 * s * (B * B) = 10 * (s * (B * B)) := by grind
    omega
  have hn1 : (1 : Int) ≤ T.length := by omega
  have hn2 : (2 : Int) ≤ T.length := by omega
  have hG := lsum_abs_le hg
  -- the weights
  have hh : ∀ a, a ∈ T → -(2 * T.length * B) ≤ T.length * g a - lsum g T ∧ T.length * g a - lsum g T ≤ 2 * T.length * B := by
    intro a ha
    have h1 := Int.mul_le_mul_of_nonneg_left (hg a ha).1 hn0
    have h2 := Int.mul_le_mul_of_nonneg_left (hg a ha).2 hn0
    have e : (T.length : Int) * -B = -(T.length * B) := by grind
    have e2 : 2 * (T.length : Int) * B = 2 * (T.length * B) := by grind
    rw [e] at h1; rw [e2]; omega
  have hsum : lsum (fun a => T.length * g a - lsum g T) T = 0 := by
    have : lsum (fun a => T.length * g a - lsum g T) T = lsum (fun a => T.length * g a + (-lsum g T)) T := lsum_ext (fun a => by omega) T
    rw [this, lsum_add, lsum_smul, lsum_const]; grind
  have hsum' : lsum (fun a => -(T.length * g a - lsum g T)) T = 0 := by
    have : lsum (fun a => -(T.length * g a - lsum g T)) T = lsum (fun a => (-1) * (T.length * g a - lsum g T)) T := lsum_ext (fun a => by omega) T
    rw [this, lsum_smul, hsum]; rfl
  have hA0 : 0 < 2 * (T.length : Int) * B := Int.mul_pos (by omega) hB
  have hD : lsum (fun t => F t t) T ≤ T.length * s := by
    have := lsum_mono (L := T) (F := fun t => F t t) (G := fun _ => s) fun a _ => hs a
    rw [lsum_const] at this; rw [Int.mul_comm]; exact this
  have key : ∀ h : ι → Int, (∀ a, a ∈ T → -(2 * T.length * B) ≤ h a) → lsum h T = 0 →
      dsum F T * ((T.length * (2 * T.length * B)) * (T.length * (2 * T.length * B))) ≤ T.length * (T.length - 1) * (2 * T.length * B * (2 * T.length * B) * dsum F T
        + 2 * (2 * T.length * B) * lsum (fun a => h a * lsum (F a) T) T + dsum (fun a b => h a * (h b * F a b)) T)
        + T.length * (T.length * (2 * T.length * B) * (2 * T.length * B * lsum (fun t => F t t) T + lsum (fun t => h t * F t t) T)) := by
    intro h h1 h2
    have hA : lsum (fun a => 2 * T.length * B + h a) T = T.length * (2 * T.length * B) := by rw [lsum_add, lsum_const, h2]; grind
    have hs := hT.sample F sym (α := fun a => 2 * T.length * B + h a) (fun t ht => by have := h1 t ht; omega) (by rw [hA]; exact Int.mul_pos (by omega) hA0)
    rw [hA, dsum_shift F sym] at hs
    have hd : lsum (fun t => (2 * T.length * B + h t) * F t t) T = 2 * T.length * B * lsum (fun t => F t t) T + lsum (fun t => h t * F t t) T := by
      rw [← lsum_smul, ← lsum_add]; apply lsum_ext; intro t; grind
    rw [hd] at hs; exact hs
  have k1 := key (fun a => T.length * g a - lsum g T) (fun a ha => (hh a ha).1) hsum
  have k2 := key (fun a => -(T.length * g a - lsum g T)) (fun a ha => by have := (hh a ha).2; omega) hsum'
  have n1 : lsum (fun a => -(T.length * g a - lsum g T) * lsum (F a) T) T = -lsum (fun a => (T.length * g a - lsum g T) * lsum (F a) T) T := by
    have : lsum (fun a => -(T.length * g a - lsum g T) * lsum (F a) T) T = lsum (fun a => (-1) * ((T.length * g a - lsum g T) * lsum (F a) T)) T := lsum_ext (fun a => by grind) T
    rw [this, lsum_smul]; omega
  have n2 : dsum (fun a b => -(T.length * g a - lsum g T) * (-(T.length * g b - lsum g T) * F a b)) T = dsum (fun a b => (T.length * g a - lsum g T) * ((T.length * g b - lsum g T) * F a b)) T := by
    unfold dsum; apply lsum_ext; intro a; apply lsum_ext; intro b; grind
  have n3 : lsum (fun a => -(T.length * g a - lsum g T) * F a a) T = -lsum (fun a => (T.length * g a - lsum g T) * F a a) T := by
    have : lsum (fun a => -(T.length * g a - lsum g T) * F a a) T = lsum (fun a => (-1) * ((T.length * g a - lsum g T) * F a a)) T := lsum_ext (fun a => by grind) T
    rw [this, lsum_smul]; omega
  rw [n1, n2, n3] at k2
  -- the row sums
  have hr : ∀ a, a ∈ T → -(T.length * s) ≤ T.length * lsum (F a) T - dsum F T ∧ T.length * lsum (F a) T - dsum F T ≤ T.length * s := by
    intro a ha
    have := hT.sum_row F sym nn s hs ha
    have e1 : (T.length : Int) * (lsum (F a) T + s) = T.length * lsum (F a) T + T.length * s := by grind
    have e2 : (T.length : Int) * (lsum (F a) T - s) = T.length * lsum (F a) T - T.length * s := by grind
    rw [e1, e2] at this; omega
  have hK := lsum_abs_le (T := T) (g := fun a => g a * (T.length * lsum (F a) T - dsum F T)) (B := B * (T.length * s)) fun a ha =>
    mul_abs_le (hg a ha).1 (hg a ha).2 (hr a ha).1 (hr a ha).2
  have eK : lsum (fun a => g a * (T.length * lsum (F a) T - dsum F T)) T = T.length * lsum (fun a => g a * lsum (F a) T) T - dsum F T * lsum g T := by
    have : lsum (fun a => g a * (T.length * lsum (F a) T - dsum F T)) T = lsum (fun a => T.length * (g a * lsum (F a) T) + (-dsum F T) * g a) T := lsum_ext (fun a => by grind) T
    rw [this, lsum_add, lsum_smul, lsum_smul]; grind
  have hGK := mul_abs_le hG.1 hG.2 hK.1 hK.2
  rw [eK] at hGK
  -- expansion of the double sum of the shifted function
  have eH : dsum (fun a b => (T.length * g a - lsum g T) * ((T.length * g b - lsum g T) * F a b)) T = T.length * T.length * dsum (fun a b => g a * (g b * F a b)) T
      - 2 * T.length * lsum g T * lsum (fun a => g a * lsum (F a) T) T + lsum g T * lsum g T * dsum F T := by
    have h1 := dsum_shift F sym (-lsum g T) (fun a => T.length * g a) T
    have e1 : dsum (fun a b => (T.length * g a - lsum g T) * ((T.length * g b - lsum g T) * F a b)) T = dsum (fun a b => (-lsum g T + T.length * g a) * ((-lsum g T + T.length * g b) * F a b)) T := by
      unfold dsum; apply lsum_ext; intro a; apply lsum_ext; intro b; grind
    have e2 : lsum (fun a => T.length * g a * lsum (F a) T) T = T.length * lsum (fun a => g a * lsum (F a) T) T := by rw [← lsum_smul]; apply lsum_ext; intro a; grind
    have e3 : dsum (fun a b => T.length * g a * (T.length * g b * F a b)) T = T.length * T.length * dsum (fun a b => g a * (g b * F a b)) T := by
      rw [← dsum_smul]; unfold dsum; apply lsum_ext; intro a; apply lsum_ext; intro b; grind
    rw [e1, h1, e2, e3]; grind
  have hS := dsum_nonneg F nn T
  generalize dsum (fun a b => (T.length * g a - lsum g T) * ((T.length * g b - lsum g T) * F a b)) T = H at *
  generalize dsum (fun a b => g a * (g b * F a b)) T = Q at *
  generalize lsum (fun a => (T.length * g a - lsum g T) * lsum (F a) T) T = L1 at *
  generalize lsum (fun a => (T.length * g a - lsum g T) * F a a) T = L2 at *
  generalize lsum (fun a => g a * lsum (F a) T) T = L3 at *
  generalize lsum (fun t => F t t) T = D at *
  generalize dsum F T = S at *
  generalize lsum g T = G at *
  generalize (T.length : Int) = n at *
  clear key hsum hsum' hh hr hK n1 n2 n3 hG
  generalize hA : 2 * n * B = A at *
  -- `(n - 1) H ≥ - n² A² s`
  have h1 : 0 ≤ n * ((n - 1) * H + A * A * S * 0 + n * (A * A) * (n * s)) := by
    have e : 2 * (n * ((n - 1) * H + n * (A * A) * D - A * A * S)) = (n * (n - 1) * (A * A * S + 2 * A * L1 + H) + n * (n * A * (A * D + L2))) + (n * (n - 1) * (A * A * S + 2 * A * -L1 + H) + n * (n * A * (A * D + -L2))) - 2 * (S * (n * A * (n * A))) := by grind
    have h0 : 0 ≤ n * ((n - 1) * H + n * (A * A) * D - A * A * S) := by omega
    have p1 : 0 ≤ n * (A * A * S) := Int.mul_nonneg hn0 (Int.mul_nonneg (mul_self_nonneg A) hS)
    have p2 : 0 ≤ n * (n * (A * A) * (n * s - D)) := Int.mul_nonneg hn0 (Int.mul_nonneg (Int.mul_nonneg hn0 (mul_self_nonneg A)) (by omega))
    have e2 : n * ((n - 1) * H + A * A * S * 0 + n * (A * A) * (n * s)) = n * ((n - 1) * H + n * (A * A) * D - A * A * S) + n * (A * A * S) + n * (n * (A * A) * (n * s - D)) := by grind
    omega
  have h2 : 0 ≤ (n - 1) * H + n * (A * A) * (n * s) := by
    rcases (show (n - 1) * H + n * (A * A) * (n * s) < 0 ∨ 0 ≤ (n - 1) * H + n * (A * A) * (n * s) by omega) with c | c
    · have := Int.mul_neg_of_pos_of_neg (show (0 : Int) < n by omega) c
      have e : n * ((n - 1) * H + A * A * S * 0 + n * (A * A) * (n * s)) = n * ((n - 1) * H + n * (A * A) * (n * s)) := by grind
      omega
    · exact c
  have hAs : 0 ≤ A * A * s := Int.mul_nonneg (mul_self_nonneg A) hs0
  have h3 : -(2 * n * (A * A * s)) ≤ H := by
    rcases (show H < -(2 * n * (A * A * s)) ∨ -(2 * n * (A * A * s)) ≤ H by omega) with c | c
    · exfalso
      have p := Int.mul_le_mul_of_nonneg_left (show H + 1 ≤ -(2 * n * (A * A * s)) by omega) (show (0 : Int) ≤ n - 1 by omega)
      have q : 0 ≤ (n - 2) * (n * (A * A * s)) := Int.mul_nonneg (by omega) (Int.mul_nonneg hn0 hAs)
      have e : (n - 1) * H + n * (A * A) * (n * s) = (n - 1) * (H + 1) - (n - 1) + n * n * (A * A * s) := by grind
      have e2 : (n - 1) * -(2 * n * (A * A * s)) = -(n * n * (A * A * s)) - (n - 2) * (n * (A * A * s)) := by grind
      omega
    · exact c
  have e1 : 2 * n * (A * A * s) = 8 * (s * (B * B) * (n * n * n)) := by rw [← hA]; grind
  have e2 : n * B * (n * (B * (n * s))) = s * (B * B) * (n * n * n) := by grind
  have e3 : G * (n * L3 - S * G) = n * G * L3 - G * G * S := by grind
  have e4 : 10 * s * (B * B) * (n * n * n) = 10 * (s * (B * B) * (n * n * n)) := by grind
  have e5 : 2 * n * G * L3 = 2 * (n * G * L3) := by grind
  rw [e2, e3] at hGK
  rw [e1] at h3
  rw [e5] at eH
  rw [e4]
  omega

/-! ### Lower bound from pair weights -/
/-- `∑ e g a g b` over a list of weighted functions -/
def gsum (Gs : List (Nat × (ι → Int))) (a b : ι) : Int :=
  match Gs with
  | [] => 0
  | p :: L => p.1 * (p.2 a * p.2 b) + gsum L a b

omit sym in
theorem dsum_gsum_mul (E : ι → ι → Int) (T : List ι) : ∀ Gs : List (Nat × (ι → Int)),
    dsum (fun a b => gsum Gs a b * E a b) T = lsum (fun p => p.1 * dsum (fun a b => p.2 a * (p.2 b * E a b)) T) Gs
  | [] => by simp only [gsum, lsum, Int.zero_mul]; rw [dsum_const]; simp
  | p :: L => by
    simp only [gsum, lsum]
    rw [← dsum_gsum_mul E T L, ← dsum_smul, ← dsum_add]
    unfold dsum; apply lsum_ext; intro a; apply lsum_ext; intro b; grind

omit sym in
/-- sum of the weights `e` -/
def esum : List (Nat × (ι → Int)) → Int
  | [] => 0
  | p :: L => p.1 + esum L
omit sym in
theorem esum_nonneg : ∀ Gs : List (Nat × (ι → Int)), 0 ≤ esum Gs
  | [] => Int.le_refl _
  | _ :: L => Int.add_nonneg (Int.natCast_nonneg _) (esum_nonneg L)
omit sym in
/-- `∑ e (∑ g) ^ 2` -/
def qsum (T : List ι) (Gs : List (Nat × (ι → Int))) : Int := lsum (fun p => p.1 * (lsum p.2 T * lsum p.2 T)) Gs

omit sym in
theorem dsum_gsum (T : List ι) (Gs : List (Nat × (ι → Int))) : dsum (fun a b => gsum Gs a b) T = qsum T Gs := by
  have h := dsum_gsum_mul (fun _ _ => 1) T Gs
  have e1 : dsum (fun a b => gsum Gs a b) T = dsum (fun a b => gsum Gs a b * 1) T := by simp only [Int.mul_one]
  rw [e1, h]
  unfold qsum; apply lsum_ext; intro p
  have e2 : dsum (fun a b => p.2 a * (p.2 b * 1)) T = dsum (fun a b => p.2 a * p.2 b) T := by simp only [Int.mul_one]
  rw [e2]; unfold dsum; rw [lsum_mul]

/-- terms of second order for a minimal list -/
theorem IsMin.second_sum {T : List ι} (nn : ∀ a b, 0 ≤ F a b) (s : Int) (hs : ∀ a, F a a ≤ s) (hs0 : 0 ≤ s) (hT : IsMin F T) (a l : Int) (ha : 0 < a) {B : Int} (hB : 0 < B) :
    ∀ Gs : List (Nat × (ι → Int)), (∀ p, p ∈ Gs → ∀ x, -B ≤ p.2 x ∧ p.2 x ≤ B) →
      qsum T Gs * (a * dsum F T - l * (T.length * T.length)) - esum Gs * (10 * a * s * (B * B) * (T.length * T.length * T.length))
        ≤ T.length * T.length * lsum (fun p => p.1 * dsum (fun x y => p.2 x * (p.2 y * (a * F x y - l))) T) Gs
  | [], _ => by simp [qsum, esum, lsum]
  | p :: L, h => by
    have ih := IsMin.second_sum nn s hs hs0 hT a l ha hB L fun q hq => h q (by simp [hq])
    have h1 := hT.second F sym nn s hs hs0 hB (g := p.2) fun x _ => h p (by simp) x
    have e1 : dsum (fun x y => p.2 x * (p.2 y * (a * F x y - l))) T = a * dsum (fun x y => p.2 x * (p.2 y * F x y)) T - l * (lsum p.2 T * lsum p.2 T) := by
      have : dsum (fun x y => p.2 x * (p.2 y * (a * F x y - l))) T = dsum (fun x y => a * (p.2 x * (p.2 y * F x y)) + (-l) * (p.2 x * p.2 y)) T := by
        unfold dsum; apply lsum_ext; intro x; apply lsum_ext; intro y; grind
      rw [this, dsum_add, dsum_smul, dsum_smul]
      have : dsum (fun x y => p.2 x * p.2 y) T = lsum p.2 T * lsum p.2 T := by unfold dsum; rw [lsum_mul]
      rw [this]; grind
    have h2 := Int.mul_le_mul_of_nonneg_left h1 (Int.mul_nonneg (Int.natCast_nonneg p.1) (Int.le_of_lt ha))
    have e2 : qsum T (p :: L) = p.1 * (lsum p.2 T * lsum p.2 T) + qsum T L := rfl
    simp only [lsum, esum]
    rw [e1, e2]
    generalize dsum (fun x y => p.2 x * (p.2 y * F x y)) T = Q at *
    generalize lsum (fun p => p.1 * dsum (fun x y => p.2 x * (p.2 y * (a * F x y - l))) T) L = R at *
    generalize lsum p.2 T = G at *
    generalize qsum T L = q at *
    generalize dsum F T = S at *
    generalize esum L = E at *
    generalize (T.length : Int) = n at *
    generalize (p.1 : Int) = e at *
    have k : (e * (G * G) + q) * (a * S - l * (n * n)) - (e + E) * (10 * a * s * (B * B) * (n * n * n))
        = (e * a * (G * G * S - 10 * s * (B * B) * (n * n * n)) - e * l * (n * n) * (G * G)) + (q * (a * S - l * (n * n)) - E * (10 * a * s * (B * B) * (n * n * n))) := by grind
    have k2 : n * n * (e * (a * Q - l * (G * G)) + R) = (e * a * (n * n * Q) - e * l * (n * n) * (G * G)) + n * n * R := by grind
    rw [k, k2]; omega

/-- Lower bound for all lists from an inequality with pair weights `w x + w y - ∑ e g x g y ≥ 1`. -/
theorem second_bound (nn : ∀ a b, 0 ≤ F a b) (s : Int) (hs : ∀ a, F a a ≤ s) (hs0 : 0 ≤ s) (a l : Int) (ha : 0 < a) (w : ι → Int) (wm : Int) (hw : ∀ x, 0 ≤ w x ∧ w x ≤ wm)
    (Gs : List (Nat × (ι → Int))) (B : Int) (hB0 : 0 < B) (hB : ∀ p, p ∈ Gs → ∀ x, -B ≤ p.2 x ∧ p.2 x ≤ B) (hW : ∀ x y, 1 ≤ w x + w y - gsum Gs x y)
    (H : ∀ T : List ι, 0 ≤ dsum (fun x y => (w x + w y - gsum Gs x y) * (a * F x y - l)) T) (T : List ι) : l * (T.length * T.length) ≤ a * dsum F T := by
  by_cases hι : ∃ x : ι, True
  · obtain ⟨x0, _⟩ := hι
    have hwm : 0 ≤ wm := Int.le_trans (hw x0).1 (hw x0).2
    have has : 0 ≤ a * s := Int.mul_nonneg (Int.le_of_lt ha) hs0
    have hE := esum_nonneg Gs
    have c1 : 0 ≤ 2 * (a * s * wm) := Int.mul_nonneg (by omega) (Int.mul_nonneg has hwm)
    have c2 : 0 ≤ esum Gs * (10 * a * s * (B * B)) := Int.mul_nonneg hE (by
      have := Int.mul_nonneg (Int.mul_nonneg (show (0 : Int) ≤ 10 by omega) has) (mul_self_nonneg B)
      have e : 10 * a * s * (B * B) = 10 * (a * s) * (B * B) := by grind
      rw [e]; exact this)
    refine blow_up F nn a l (2 * (a * s * wm) + esum Gs * (10 * a * s * (B * B))) ha (Int.add_nonneg c1 c2) (fun T hT => ?_) T
    by_cases hn : T.length = 0
    · have : T = [] := List.eq_nil_of_length_eq_zero hn
      subst this; simp [dsum, lsum]
    have hn1 : (0 : Int) < T.length := by omega
    have h0 := H T
    -- first order
    have f1 : T.length * dsum (fun x y => w x * (a * F x y - l)) T ≤ lsum w T * (a * dsum F T - l * (T.length * T.length) + a * s * T.length) := by
      have e1 : T.length * dsum (fun x y => w x * (a * F x y - l)) T = lsum (fun x => w x * (a * (T.length * lsum (F x) T) - l * (T.length * T.length))) T := by
        unfold dsum
        rw [← lsum_smul]
        apply lsum_ext; intro x
        have : lsum (fun y => w x * (a * F x y - l)) T = w x * (a * lsum (F x) T - l * T.length) := by
          rw [lsum_smul]
          have : lsum (fun y => a * F x y - l) T = lsum (fun y => a * F x y + -l) T := lsum_ext (fun y => by omega) T
          rw [this, lsum_add, lsum_smul, lsum_const]; grind
        rw [this]; grind
      rw [e1, ← lsum_smul_right]
      apply lsum_mono; intro x hx
      apply Int.mul_le_mul_of_nonneg_left _ (hw x).1
      have r := (hT.sum_row F sym nn s hs hx).2
      have e2 : (T.length : Int) * (lsum (F x) T - s) = T.length * lsum (F x) T - s * T.length := by grind
      rw [e2] at r
      have := Int.mul_le_mul_of_nonneg_left (show T.length * lsum (F x) T ≤ dsum F T + s * T.length by omega) (Int.le_of_lt ha)
      have e3 : a * (dsum F T + s * T.length) = a * dsum F T + a * s * T.length := by grind
      omega
    have f2 : dsum (fun x y => w y * (a * F x y - l)) T = dsum (fun x y => w x * (a * F x y - l)) T := by
      unfold dsum
      rw [lsum_comm (fun x y => w y * (a * F x y - l)) T T]
      apply lsum_ext; intro y; apply lsum_ext; intro x; rw [sym x y]
    -- second order
    have f3 := hT.second_sum F sym nn s hs hs0 a l ha hB0 Gs hB
    rw [← dsum_gsum_mul (fun x y => a * F x y - l) T Gs] at f3
    -- positive total weight
    have f4 : (T.length : Int) * T.length ≤ 2 * (T.length * lsum w T) - qsum T Gs := by
      have h1 := dsum_mono (L := T) (F := fun _ _ => 1) (G := fun x y => w x + w y - gsum Gs x y) fun x _ y _ => hW x y
      rw [dsum_const] at h1
      have e1 : dsum (fun x y => w x + w y - gsum Gs x y) T = dsum (fun x y => w x + (w y + (-1) * gsum Gs x y)) T := by
        unfold dsum; apply lsum_ext; intro x; apply lsum_ext; intro y
        show w x + w y - gsum Gs x y = w x + (w y + (-1) * gsum Gs x y); omega
      have e2 : dsum (fun x _ => w x) T = T.length * lsum w T := by
        unfold dsum
        rw [lsum_ext (fun x => lsum_const (w x) T), lsum_smul_right, Int.mul_comm]
      have e3 : dsum (fun _ y => w y) T = T.length * lsum w T := by unfold dsum; rw [lsum_const, Int.mul_comm]
      rw [e1, dsum_add, dsum_add, dsum_smul, e2, e3, dsum_gsum] at h1
      omega
    have hC := Int.add_nonneg c1 c2
    have hω := lsum_abs_le (T := T) (g := w) (B := wm) fun x _ => ⟨by have := (hw x).1; omega, (hw x).2⟩
    -- total
    have e0 : dsum (fun x y => (w x + w y - gsum Gs x y) * (a * F x y - l)) T = dsum (fun x y => w x * (a * F x y - l)) T + (dsum (fun x y => w y * (a * F x y - l)) T
        - dsum (fun x y => gsum Gs x y * (a * F x y - l)) T) := by
      have : dsum (fun x y => (w x + w y - gsum Gs x y) * (a * F x y - l)) T = dsum (fun x y => w x * (a * F x y - l) + (w y * (a * F x y - l) + (-1) * (gsum Gs x y * (a * F x y - l)))) T := by
        unfold dsum; apply lsum_ext; intro x; apply lsum_ext; intro y; grind
      rw [this, dsum_add, dsum_add, dsum_smul]; omega
    rw [e0, f2] at h0
    generalize dsum (fun x y => w x * (a * F x y - l)) T = P1 at *
    generalize dsum (fun x y => gsum Gs x y * (a * F x y - l)) T = P2 at *
    generalize lsum w T = ω at *
    generalize qsum T Gs = q at *
    generalize esum Gs = E at *
    generalize dsum F T = S at *
    generalize (T.length : Int) = n at *
    generalize hX : a * S - l * (n * n) = X at *
    -- `0 ≤ X (2 n ω - q) + n³ C`
    have g1 := Int.mul_le_mul_of_nonneg_left f1 (Int.le_of_lt hn1)
    have g2 : 0 ≤ n * n * (P1 + (P1 - P2)) := Int.mul_nonneg (Int.le_of_lt (Int.mul_pos hn1 hn1)) h0
    have e1 : n * n * (P1 + (P1 - P2)) = 2 * (n * (n * P1)) - n * n * P2 := by grind
    have e2 : n * (ω * (X + a * s * n)) = X * (n * ω) + a * s * (n * n) * ω := by grind
    have g3 : a * s * (n * n) * ω ≤ a * s * (n * n) * (n * wm) := Int.mul_le_mul_of_nonneg_left hω.2 (Int.mul_nonneg has (Int.le_of_lt (Int.mul_pos hn1 hn1)))
    have g4 : 0 ≤ X * (2 * (n * ω) - q) + n * n * n * (2 * (a * s * wm) + E * (10 * a * s * (B * B))) := by
      have e3 : X * (2 * (n * ω) - q) + n * n * n * (2 * (a * s * wm) + E * (10 * a * s * (B * B))) = 2 * (X * (n * ω) + a * s * (n * n) * (n * wm)) - (q * X - E * (10 * a * s * (B * B) * (n * n * n))) := by grind
      rw [e3]; omega
    generalize 2 * (a * s * wm) + E * (10 * a * s * (B * B)) = C at *
    rcases (show X < 0 ∨ 0 ≤ X by omega) with hX0 | hX0
    · have g5 := Int.mul_nonneg_of_nonpos_of_nonpos (a := X) (b := n * n - (2 * (n * ω) - q)) (Int.le_of_lt hX0) (by omega)
      have e4 : X * (n * n - (2 * (n * ω) - q)) = n * n * X - X * (2 * (n * ω) - q) := by grind
      have g6 : 0 ≤ n * n * (X + C * n) := by
        have e5 : n * n * (X + C * n) = n * n * X + n * n * n * C := by grind
        omega
      rcases (show X + C * n < 0 ∨ 0 ≤ X + C * n by omega) with c | c
      · have := Int.mul_neg_of_pos_of_neg (Int.mul_pos hn1 hn1) c; omega
      · omega
    · have := Int.mul_nonneg hC (Int.le_of_lt hn1)
      omega
  · have : T = [] := by
      cases T with
      | nil => rfl
      | cons x L => exact absurd ⟨x, trivial⟩ hι
    subst this; simp [dsum, lsum]
end BookCrossing
