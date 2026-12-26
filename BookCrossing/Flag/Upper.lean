import BookCrossing.Check.Drawing
/-! # A drawing for all `m` and `n`

Both parts are divided into three classes that alternate around the circle, and the page of an edge is the sum of the classes modulo 3 (de Klerk, Pasechnik and Salazar). -/
namespace BookCrossing.Flag
open BookCrossing

/-- positions: six blocks, filled alternately by the classes modulo 3 of both parts -/
def drawing (m n : Nat) : BookDrawing m n 3 where
  a i := 2 * (i.val % 3) * (m + n) + i.val
  b p := (2 * (p.val % 3) + 1) * (m + n) + p.val
  a_inj i j h := by
    have hi := i.isLt
    have hj := j.isLt
    have h3 : i.val % 3 = j.val % 3 := by
      have h1 : i.val % 3 < 3 := Nat.mod_lt _ (by decide)
      have h2 : j.val % 3 < 3 := Nat.mod_lt _ (by decide)
      generalize i.val % 3 = u at *
      generalize j.val % 3 = v at *
      rcases (by omega : u = 0 ∨ u = 1 ∨ u = 2) with rfl | rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1 ∨ v = 2) with rfl | rfl | rfl <;> omega
    rw [h3] at h
    exact Fin.ext (by omega)
  b_inj i j h := by
    have hi := i.isLt
    have hj := j.isLt
    have h3 : i.val % 3 = j.val % 3 := by
      have h1 : i.val % 3 < 3 := Nat.mod_lt _ (by decide)
      have h2 : j.val % 3 < 3 := Nat.mod_lt _ (by decide)
      generalize i.val % 3 = u at *
      generalize j.val % 3 = v at *
      rcases (by omega : u = 0 ∨ u = 1 ∨ u = 2) with rfl | rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1 ∨ v = 2) with rfl | rfl | rfl <;> omega
    rw [h3] at h
    exact Fin.ext (by omega)
  ab i p h := by
    have hi := i.isLt
    have hp := p.isLt
    have h1 : i.val % 3 < 3 := Nat.mod_lt _ (by decide)
    have h2 : p.val % 3 < 3 := Nat.mod_lt _ (by decide)
    generalize i.val % 3 = u at *
    generalize p.val % 3 = v at *
    rcases (by omega : u = 0 ∨ u = 1 ∨ u = 2) with rfl | rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1 ∨ v = 2) with rfl | rfl | rfl <;> omega
  page i p := ⟨(i.val % 3 + p.val % 3) % 3, Nat.mod_lt _ (by decide)⟩

/-- number of pairs `i < j` below `m` in the same class -/
def T (m : Nat) : Nat := sumFin m fun i => sumFin m fun j => if i.val < j.val ∧ i.val % 3 = j.val % 3 then 1 else 0

theorem sumFin_le {n : Nat} {F G : Fin n → Nat} (h : ∀ i, F i ≤ G i) : sumFin n F ≤ sumFin n G := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [sumFin_last, sumFin_last]; exact Nat.add_le_add (ih fun i => h i.castSucc) (h (Fin.last n))
theorem class_count (r : Nat) (hr : r < 3) : ∀ m : Nat, (sumFin m fun i => if i.val % 3 = r then 1 else 0) = (m + 2 - r) / 3
  | 0 => by show 0 = _; omega
  | m + 1 => by
    rw [sumFin_last]
    have h1 := class_count r hr m
    show (sumFin m fun i => if i.val % 3 = r then 1 else 0) + (if m % 3 = r then 1 else 0) = _
    rw [h1]
    split <;> omega
theorem T_succ (m : Nat) : T (m + 1) = T m + m / 3 := by
  unfold T
  rw [sumFin_last]
  have h1 : (sumFin (m + 1) fun j => if (Fin.last m).val < j.val ∧ (Fin.last m).val % 3 = j.val % 3 then 1 else 0) = 0 := by
    refine (sumFin_congr fun j => ?_).trans (sumFin_zero (m + 1))
    have h : (Fin.last m).val = m := rfl
    have hj := j.isLt
    exact ite_eq_right fun h2 => by omega
  have h2 : (sumFin m fun i => sumFin (m + 1) fun j => if i.castSucc.val < j.val ∧ i.castSucc.val % 3 = j.val % 3 then 1 else 0) =
      (sumFin m fun i => sumFin m fun j => if i.val < j.val ∧ i.val % 3 = j.val % 3 then 1 else 0) + sumFin m fun i => if i.val % 3 = m % 3 then 1 else 0 := by
    rw [← sumFin_add]
    apply sumFin_congr; intro i
    rw [sumFin_last]
    congr 1
    show (if i.val < m ∧ i.val % 3 = m % 3 then 1 else 0) = _
    have hi := i.isLt
    by_cases h : i.val % 3 = m % 3
    · rw [ite_eq_left ⟨hi, h⟩, ite_eq_left h]
    · rw [ite_eq_right fun h2 => h h2.2, ite_eq_right h]
  rw [h1, h2, class_count _ (Nat.mod_lt _ (by decide))]
  omega
/-- the exact number: `(m - 1) (m - 2) / 6`, rounded down -/
theorem T_eq : ∀ m : Nat, 6 * T (m + 1) + (if (m + 1) % 3 = 0 then 2 else 0) = m * (m - 1)
  | 0 => by decide
  | m + 1 => by
    have h := T_eq m
    have h2 : m + 1 - 1 = m := rfl
    rw [T_succ, h2]
    have e : (m + 1) * m = m * (m - 1) + 2 * m := by
      cases m with
      | zero => rfl
      | succ k => have : k + 1 - 1 = k := rfl
                  rw [this]; grind
    rw [e]
    split at h <;> split <;> omega
/-- closed formula -/
theorem T_div (m : Nat) : T m = (m - 1) * (m - 2) / 6 := by
  cases m with
  | zero => decide
  | succ m =>
    have h := T_eq m
    have h1 : m + 1 - 1 = m := rfl
    have h2 : m + 1 - 2 = m - 1 := rfl
    rw [h1, h2]
    split at h <;> omega

/-- only chords between the same two classes cross, and only if the ends are in the same order -/
theorem crossing_classes (m n i j p q : Nat) (hi : i < m) (hj : j < m) (hp : p < n) (hq : q < n) (hpq : p < q) (hc : (i % 3 + p % 3) % 3 = (j % 3 + q % 3) % 3)
    (h : Alternate (2 * (i % 3) * (m + n) + i) ((2 * (p % 3) + 1) * (m + n) + p) (2 * (j % 3) * (m + n) + j) ((2 * (q % 3) + 1) * (m + n) + q)) :
    (i < j ∧ i % 3 = j % 3) ∧ p % 3 = q % 3 := by
  have h1 : i % 3 < 3 := Nat.mod_lt _ (by decide)
  have h2 : p % 3 < 3 := Nat.mod_lt _ (by decide)
  have h3 : j % 3 < 3 := Nat.mod_lt _ (by decide)
  have h4 : q % 3 < 3 := Nat.mod_lt _ (by decide)
  generalize i % 3 = u at *
  generalize p % 3 = v at *
  generalize j % 3 = u' at *
  generalize q % 3 = v' at *
  unfold Alternate at h
  rcases (by omega : u = 0 ∨ u = 1 ∨ u = 2) with rfl | rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1 ∨ v = 2) with rfl | rfl | rfl <;>
  rcases (by omega : u' = 0 ∨ u' = 1 ∨ u' = 2) with rfl | rfl | rfl <;> rcases (by omega : v' = 0 ∨ v' = 1 ∨ v' = 2) with rfl | rfl | rfl <;>
  first
    | exact absurd hc (by decide)
    | omega

/-- number of crossings of the drawing -/
theorem drawing_crossings (m n : Nat) : crossings (drawing m n) ≤ (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) := by
  have h1 : crossings (drawing m n) ≤ sumFin n fun p => sumFin n fun q => T m * if p.val < q.val ∧ p.val % 3 = q.val % 3 then 1 else 0 := by
    apply sumFin_le; intro p
    apply sumFin_le; intro q
    by_cases hpq : p < q
    · rw [ite_eq_left hpq]
      by_cases hc : p.val % 3 = q.val % 3
      · rw [ite_eq_left ⟨hpq, hc⟩, Nat.mul_one]
        apply sumFin_le; intro i
        apply sumFin_le; intro j
        by_cases h : (drawing m n).page i p = (drawing m n).page j q ∧ Alternate ((drawing m n).a i) ((drawing m n).b p) ((drawing m n).a j) ((drawing m n).b q)
        · rw [ite_eq_left h, ite_eq_left (crossing_classes m n i j p q i.isLt j.isLt p.isLt q.isLt hpq (congrArg Fin.val h.1) h.2).1]; exact Nat.le_refl _
        · rw [ite_eq_right h]; exact Nat.zero_le _
      · rw [ite_eq_right fun h => hc h.2, Nat.mul_zero]
        have : (sumFin m fun i => sumFin m fun j => if (drawing m n).page i p = (drawing m n).page j q ∧ Alternate ((drawing m n).a i) ((drawing m n).b p) ((drawing m n).a j) ((drawing m n).b q) then 1 else 0) = 0 := by
          refine (sumFin_congr fun i => (sumFin_congr fun j => ?_).trans (sumFin_zero m)).trans (sumFin_zero m)
          by_cases h : (drawing m n).page i p = (drawing m n).page j q ∧ Alternate ((drawing m n).a i) ((drawing m n).b p) ((drawing m n).a j) ((drawing m n).b q)
          · exact absurd (crossing_classes m n i j p q i.isLt j.isLt p.isLt q.isLt hpq (congrArg Fin.val h.1) h.2).2 hc
          · exact ite_eq_right h
        rw [this]; exact Nat.le_refl _
    · rw [ite_eq_right hpq]; exact Nat.zero_le _
  have h2 : (sumFin n fun p => sumFin n fun q => T m * if p.val < q.val ∧ p.val % 3 = q.val % 3 then 1 else 0) = T m * T n := by
    have mul : ∀ (N : Nat) (F : Fin N → Nat), sumFin N (fun i => T m * F i) = T m * sumFin N F := by
      intro N
      induction N with
      | zero => intro F; rfl
      | succ N ih => intro F; rw [sumFin_last, sumFin_last, ih, Nat.mul_add]
    rw [sumFin_congr fun p => mul n _, mul]; rfl
  rw [h2, T_div, T_div] at h1
  exact h1
end BookCrossing.Flag
