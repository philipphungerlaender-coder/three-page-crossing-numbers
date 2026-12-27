import BookCrossing.OnePage.Count
import BookCrossing.OnePage.BlowUp
/-! # A drawing of `K_{m,n}` on `k` pages, for all `k`

Both parts are divided into `k` classes that alternate around the circle, and the page of an edge is the sum of the two classes modulo `k` (de Klerk, Pasechnik and Salazar).
The drawing has at most `(1 / k²) (m choose 2) (n choose 2)` crossings. -/
namespace BookCrossing.OnePage
open BookCrossing

/-- positions with class `g` and rank `x < N` inside the class are compared first by the class -/
theorem lex_lt {g h x y N : Nat} (hx : x < N) (hy : y < N) : g * N + x < h * N + y ↔ g < h ∨ (g = h ∧ x < y) := by
  constructor
  · intro hl
    rcases Nat.lt_trichotomy g h with h1 | h1 | h1
    · exact Or.inl h1
    · subst h1; exact Or.inr ⟨rfl, by omega⟩
    · exact absurd (copy_lt (t := x) h1 hy) (by omega)
  · rintro (h1 | ⟨rfl, h2⟩)
    · exact copy_lt h1 hx
    · omega

theorem lex_eq {g h x y N : Nat} (hx : x < N) (hy : y < N) (e : g * N + x = h * N + y) : g = h ∧ x = y := by
  have h1 := lex_lt (g := g) (h := h) hx hy
  have h2 := lex_lt (g := h) (h := g) hy hx
  omega

/-- the drawing: `2 k` blocks, filled alternately by the classes modulo `k` of both parts -/
def classDrawing (m n k : Nat) (hk : 0 < k) : BookDrawing m n k where
  a i := 2 * (i.val % k) * (m + n) + i.val
  b p := (2 * (p.val % k) + 1) * (m + n) + p.val
  a_inj i j h := Fin.ext (lex_eq (by omega) (by omega) h).2
  b_inj i j h := Fin.ext (lex_eq (by omega) (by omega) h).2
  ab i p h := by have := (lex_eq (by omega) (by omega) h).1; omega
  page i p := ⟨(i.val % k + p.val % k) % k, Nat.mod_lt _ hk⟩

/-- number of pairs `i < j` below `m` in the same class -/
def sameClass (k m : Nat) : Nat := sumFin m fun i => sumFin m fun j => if i.val < j.val ∧ i.val % k = j.val % k then 1 else 0

theorem sumFin_mono {n : Nat} {F G : Fin n → Nat} (h : ∀ i, F i ≤ G i) : sumFin n F ≤ sumFin n G := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [sumFin_last, sumFin_last]; exact Nat.add_le_add (ih fun i => h i.castSucc) (h (Fin.last n))
theorem succ_div_mod (k q t : Nat) (hk : 0 < k) (ht : t < k) : (k * q + t + 1) / k = (if t + 1 = k then q + 1 else q) ∧ (k * q + t + 1) % k = (if t + 1 = k then 0 else t + 1) := by
  rw [Nat.add_assoc, Nat.mul_add_div hk, Nat.mul_add_mod]
  by_cases h : t + 1 = k
  · rw [ite_eq_left h, ite_eq_left h, h, Nat.div_self hk, Nat.mod_self]; exact ⟨rfl, rfl⟩
  · rw [ite_eq_right h, ite_eq_right h, Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact ⟨rfl, rfl⟩
theorem class_count (k r : Nat) (hk : 0 < k) (hr : r < k) : ∀ m : Nat, (sumFin m fun i => if i.val % k = r then 1 else 0) = m / k + (if r < m % k then 1 else 0)
  | 0 => by rw [Nat.zero_div, Nat.zero_mod]; rfl
  | m + 1 => by
    rw [sumFin_last]
    show (sumFin m fun i => if i.val % k = r then 1 else 0) + (if m % k = r then 1 else 0) = _
    rw [class_count k r hk hr m]
    have h1 := succ_div_mod k (m / k) (m % k) hk (Nat.mod_lt _ hk)
    rw [Nat.div_add_mod] at h1
    rw [h1.1, h1.2]
    have h2 := Nat.mod_lt m hk
    generalize m % k = t at *
    generalize m / k = q at *
    by_cases h : t + 1 = k
    · rw [ite_eq_left h, ite_eq_left h]; split <;> split <;> first | omega | (split <;> omega)
    · rw [ite_eq_right h, ite_eq_right h]; split <;> split <;> first | omega | (split <;> omega)
theorem sameClass_succ (k m : Nat) (hk : 0 < k) : sameClass k (m + 1) = sameClass k m + m / k := by
  unfold sameClass
  rw [sumFin_last]
  have h1 : (sumFin (m + 1) fun j => if (Fin.last m).val < j.val ∧ (Fin.last m).val % k = j.val % k then 1 else 0) = 0 := by
    refine (sumFin_congr fun j => ?_).trans (sumFin_zero (m + 1))
    have h : (Fin.last m).val = m := rfl
    have hj := j.isLt
    exact ite_eq_right fun h2 => by omega
  have h2 : (sumFin m fun i => sumFin (m + 1) fun j => if i.castSucc.val < j.val ∧ i.castSucc.val % k = j.val % k then 1 else 0) =
      (sumFin m fun i => sumFin m fun j => if i.val < j.val ∧ i.val % k = j.val % k then 1 else 0) + sumFin m fun i => if i.val % k = m % k then 1 else 0 := by
    rw [← sumFin_add]
    apply sumFin_congr; intro i
    rw [sumFin_last]
    congr 1
    show (if i.val < m ∧ i.val % k = m % k then 1 else 0) = _
    have hi := i.isLt
    by_cases h : i.val % k = m % k
    · rw [ite_eq_left ⟨hi, h⟩, ite_eq_left h]
    · rw [ite_eq_right fun h2 => h h2.2, ite_eq_right h]
  rw [h1, h2, class_count k _ hk (Nat.mod_lt _ hk), ite_eq_right (Nat.lt_irrefl _)]; omega
theorem sameClass_le (k : Nat) (hk : 0 < k) : ∀ m : Nat, 2 * k * sameClass k m ≤ m * (m - 1)
  | 0 => by show 2 * k * 0 ≤ _; omega
  | m + 1 => by
    rw [sameClass_succ k m hk, Nat.mul_add]
    have h1 := sameClass_le k hk m
    have h2 : k * (m / k) ≤ m := Nat.mul_div_le m k
    have h3 : 2 * k * (m / k) = 2 * (k * (m / k)) := Nat.mul_assoc ..
    have h4 : (m + 1) * (m + 1 - 1) = m * (m - 1) + 2 * m := by cases m with | zero => rfl | succ m => simp only [Nat.add_sub_cancel]; grind
    omega

/-- two sums below `2 k` with the same remainder -/
theorem mod_two {k u v : Nat} (hk : 0 < k) (hu : u < 2 * k) (hv : v < 2 * k) (h : u % k = v % k) : u = v ∨ u = v + k ∨ v = u + k := by
  have key : ∀ w, w < 2 * k → w % k = w ∧ w < k ∨ w % k + k = w := by
    intro w hw
    by_cases h1 : w < k
    · exact Or.inl ⟨Nat.mod_eq_of_lt h1, h1⟩
    · right
      have h2 : (w - k + k) % k = (w - k) % k := Nat.add_mod_right ..
      rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt (show w - k < k by omega)] at h2
      omega
  have h1 := key u hu
  have h2 := key v hv
  omega
/-- only edges between the same two classes cross -/
theorem crossing_classes {m n k : Nat} (hk : 0 < k) (i j : Fin m) (p q : Fin n) (hpq : p.val < q.val)
    (h : (classDrawing m n k hk).page i p = (classDrawing m n k hk).page j q ∧
      Alternate ((classDrawing m n k hk).a i) ((classDrawing m n k hk).b p) ((classDrawing m n k hk).a j) ((classDrawing m n k hk).b q)) :
    (i.val < j.val ∧ i.val % k = j.val % k) ∧ p.val % k = q.val % k := by
  obtain ⟨h1, h2⟩ := h
  have h3 : (i.val % k + p.val % k) % k = (j.val % k + q.val % k) % k := congrArg Fin.val h1
  have b1 := Nat.mod_lt i.val hk
  have b2 := Nat.mod_lt j.val hk
  have b3 := Nat.mod_lt p.val hk
  have b4 := Nat.mod_lt q.val hk
  have h4 := mod_two hk (by omega) (by omega) h3
  have i1 := i.isLt
  have i2 := j.isLt
  have i3 := p.isLt
  have i4 := q.isLt
  rw [alternate_iff] at h2
  simp only [classDrawing] at h2
  rw [lex_lt (by omega) (by omega), lex_lt (by omega) (by omega), lex_lt (by omega) (by omega), lex_lt (by omega) (by omega),
    lex_lt (by omega) (by omega), lex_lt (by omega) (by omega), lex_lt (by omega) (by omega), lex_lt (by omega) (by omega)] at h2
  omega
theorem sumFin_mul (c : Nat) (n : Nat) (F : Fin n → Nat) : sumFin n (fun i => F i * c) = sumFin n F * c := by
  induction n with
  | zero => exact (Nat.zero_mul c).symm
  | succ n ih => rw [sumFin_last, sumFin_last, ih, Nat.add_mul]
theorem crossings_classDrawing (m n k : Nat) (hk : 0 < k) : crossings (classDrawing m n k hk) ≤ sameClass k n * sameClass k m := by
  unfold crossings
  have h : sameClass k n * sameClass k m = sumFin n fun p => sumFin n fun q => (if p.val < q.val ∧ p.val % k = q.val % k then 1 else 0) * sameClass k m := by
    rw [sameClass, ← sumFin_mul]
    exact sumFin_congr fun p => (sumFin_mul _ _ _).symm
  rw [h]
  apply sumFin_mono; intro p
  apply sumFin_mono; intro q
  by_cases h1 : p < q
  · rw [ite_eq_left h1]
    by_cases h2 : p.val % k = q.val % k
    · rw [ite_eq_left ⟨h1, h2⟩, Nat.one_mul]
      unfold sameClass
      apply sumFin_mono; intro i
      apply sumFin_mono; intro j
      split
      · next h3 => rw [ite_eq_left (crossing_classes hk i j p q h1 h3).1]; exact Nat.le_refl _
      · exact Nat.zero_le _
    · rw [ite_eq_right fun h3 => h2 h3.2, Nat.zero_mul]
      refine Nat.le_of_eq ((sumFin_congr fun i => ?_).trans (sumFin_zero m))
      refine (sumFin_congr fun j => ?_).trans (sumFin_zero m)
      exact ite_eq_right fun h3 => h2 (crossing_classes hk i j p q h1 h3).2
  · rw [ite_eq_right h1]; exact Nat.zero_le _

/-- **Upper bound** (de Klerk, Pasechnik and Salazar): the drawing has at most `(1 / k²) (m choose 2) (n choose 2)` crossings. -/
theorem upper_bound (m n k : Nat) (hk : 0 < k) : 4 * (k * k) * crossings (classDrawing m n k hk) ≤ m * (m - 1) * (n * (n - 1)) := by
  have h1 := Nat.mul_le_mul (sameClass_le k hk m) (sameClass_le k hk n)
  have h2 := Nat.mul_le_mul_left (4 * (k * k)) (crossings_classDrawing m n k hk)
  have h3 : 4 * (k * k) * (sameClass k n * sameClass k m) = 2 * k * sameClass k m * (2 * k * sameClass k n) := by grind
  omega

/-- The number of pairs in `k` classes of sizes `⌊m/k⌋` and `⌈m/k⌉`, in closed form. -/
theorem sameClass_eq (k : Nat) (hk : 0 < k) : ∀ m : Nat, 2 * sameClass k m = m / k * (m + m % k - k)
  | 0 => by rw [Nat.zero_div, Nat.zero_mul]; rfl
  | m + 1 => by
    rw [sameClass_succ k m hk, Nat.mul_add, sameClass_eq k hk m]
    have h1 := succ_div_mod k (m / k) (m % k) hk (Nat.mod_lt _ hk)
    have h2 := Nat.mod_lt m hk
    have h3 := Nat.div_add_mod m k
    rw [h3] at h1
    rw [h1.1, h1.2]
    generalize m % k = t at *
    generalize m / k = q at *
    subst h3
    rcases Nat.eq_zero_or_pos q with hq | hq
    · subst hq
      by_cases h : t + 1 = k
      · rw [ite_eq_left h, ite_eq_left h]; omega
      · rw [ite_eq_right h, ite_eq_right h]; omega
    · obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
      have e1 : k * (p + 1) + t + t - k = k * p + 2 * t := by rw [Nat.mul_add]; omega
      by_cases h : t + 1 = k
      · rw [ite_eq_left h, ite_eq_left h, e1]
        have e2 : k * (p + 1) + t + 1 + 0 - k = k * p + k := by rw [Nat.mul_add]; omega
        rw [e2]
        subst h
        grind
      · rw [ite_eq_right h, ite_eq_right h, e1]
        have e2 : k * (p + 1) + t + 1 + (t + 1) - k = k * p + 2 * t + 2 := by rw [Nat.mul_add]; omega
        rw [e2]
        grind
/-- The drawing of de Klerk, Pasechnik and Salazar has at most as many crossings as there are pairs of pairs of vertices in the same class. -/
theorem upper_bound_classes (m n k : Nat) (hk : 0 < k) : 4 * crossings (classDrawing m n k hk) ≤ m / k * (m + m % k - k) * (n / k * (n + n % k - k)) := by
  rw [← sameClass_eq k hk m, ← sameClass_eq k hk n]
  have h := crossings_classDrawing m n k hk
  have e : 2 * sameClass k m * (2 * sameClass k n) = 4 * (sameClass k n * sameClass k m) := by grind
  rw [e]; omega

/-- The crossing number exists. -/
theorem exists_crossing_number (m n k : Nat) (hk : 0 < k) : ∃ c, IsBookCrossingNumber m n k c := by
  have h : ∀ t : Nat, ∀ D : BookDrawing m n k, crossings D ≤ t → ∃ c, IsBookCrossingNumber m n k c := by
    intro t
    induction t with
    | zero => exact fun D hD => ⟨crossings D, ⟨D, rfl⟩, fun D' => by omega⟩
    | succ t ih =>
      intro D hD
      by_cases h : ∃ D' : BookDrawing m n k, crossings D' < crossings D
      · obtain ⟨D', hD'⟩ := h
        exact ih D' (by omega)
      · exact ⟨crossings D, ⟨D, rfl⟩, fun D' => Nat.le_of_not_lt fun h' => h ⟨D', h'⟩⟩
  exact h _ (classDrawing m n k hk) (Nat.le_refl _)
end BookCrossing.OnePage
