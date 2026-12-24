import BookCrossing.Check.Plain
import BookCrossing.K7.Check_00
import BookCrossing.K7.Check_01
import BookCrossing.K7.Check_02
import BookCrossing.K7.Check_03
import BookCrossing.K7.Check_04
import BookCrossing.K7.Check_05
import BookCrossing.K7.Check_06
import BookCrossing.K7.Check_11
import BookCrossing.K7.Check_12
import BookCrossing.K7.Check_13
import BookCrossing.K7.Check_14
import BookCrossing.K7.Check_15
import BookCrossing.K7.Check_16
import BookCrossing.K7.Check_22
import BookCrossing.K7.Check_23
import BookCrossing.K7.Check_24
import BookCrossing.K7.Check_25
import BookCrossing.K7.Check_26
import BookCrossing.K7.Check_33
import BookCrossing.K7.Check_34
import BookCrossing.K7.Check_35
import BookCrossing.K7.Check_36
import BookCrossing.K7.Check_44
import BookCrossing.K7.Check_45
import BookCrossing.K7.Check_46
import BookCrossing.K7.Check_55
import BookCrossing.K7.Check_56
import BookCrossing.K7.Check_66
/-! # The lower bound for `K_{7,n}` -/
namespace BookCrossing.K7
open BookCrossing BookCrossing.Check

theorem checks (g h : Nat) (h1 : g ≤ h) (h2 : h < 7) : C7.check g h = true := by
  have h3 : g < 7 := Nat.lt_of_le_of_lt h1 h2
  match g, h, h1, h2 with
  | 0, 0, _, _ => exact k_00
  | 0, 1, _, _ => exact k_01
  | 0, 2, _, _ => exact k_02
  | 0, 3, _, _ => exact k_03
  | 0, 4, _, _ => exact k_04
  | 0, 5, _, _ => exact k_05
  | 0, 6, _, _ => exact k_06
  | 1, 1, _, _ => exact k_11
  | 1, 2, _, _ => exact k_12
  | 1, 3, _, _ => exact k_13
  | 1, 4, _, _ => exact k_14
  | 1, 5, _, _ => exact k_15
  | 1, 6, _, _ => exact k_16
  | 2, 2, _, _ => exact k_22
  | 2, 3, _, _ => exact k_23
  | 2, 4, _, _ => exact k_24
  | 2, 5, _, _ => exact k_25
  | 2, 6, _, _ => exact k_26
  | 3, 3, _, _ => exact k_33
  | 3, 4, _, _ => exact k_34
  | 3, 5, _, _ => exact k_35
  | 3, 6, _, _ => exact k_36
  | 4, 4, _, _ => exact k_44
  | 4, 5, _, _ => exact k_45
  | 4, 6, _, _ => exact k_46
  | 5, 5, _, _ => exact k_55
  | 5, 6, _, _ => exact k_56
  | 6, 6, _, _ => exact k_66

theorem page : ∀ φ, φ ∈ C7.Lt → ∀ q g, φ.lit q g = φ.lit 0 g := by
  have : ∀ φ, φ ∈ Lt7 → ∀ q g, φ.lit q g = φ.lit 0 g := by
    intro φ h
    simp only [Lt7, List.mem_cons, List.not_mem_nil, or_false] at h
    repeat (rcases h with h | h; · subst h; intro _ _; rfl)
    subst h; intro _ _; rfl
  exact this

/-- Every 3-page drawing of `K_{7,n}` has at least `(79 n² - 1050 n) / 100` crossings. -/
theorem lower_bound (n : Nat) (D : BookDrawing 7 n 3) : 79 * (n * n) ≤ 100 * crossings D + 1050 * n :=
  C7.plain_lower 79 50 68719476736 21 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) cap page checks (by decide +kernel) n D
end BookCrossing.K7
