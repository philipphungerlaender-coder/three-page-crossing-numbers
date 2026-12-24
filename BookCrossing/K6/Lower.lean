import BookCrossing.Check.Plain
import BookCrossing.K6.Check_00
import BookCrossing.K6.Check_01
import BookCrossing.K6.Check_02
import BookCrossing.K6.Check_03
import BookCrossing.K6.Check_04
import BookCrossing.K6.Check_05
import BookCrossing.K6.Check_11
import BookCrossing.K6.Check_12
import BookCrossing.K6.Check_13
import BookCrossing.K6.Check_14
import BookCrossing.K6.Check_15
import BookCrossing.K6.Check_22
import BookCrossing.K6.Check_23
import BookCrossing.K6.Check_24
import BookCrossing.K6.Check_25
import BookCrossing.K6.Check_33
import BookCrossing.K6.Check_34
import BookCrossing.K6.Check_35
import BookCrossing.K6.Check_44
import BookCrossing.K6.Check_45
import BookCrossing.K6.Check_55
/-! # The lower bound for `K_{6,n}` -/
namespace BookCrossing.K6
open BookCrossing BookCrossing.Check

theorem checks (g h : Nat) (h1 : g ≤ h) (h2 : h < 6) : C6.check g h = true := by
  have h3 : g < 6 := Nat.lt_of_le_of_lt h1 h2
  match g, h, h1, h2 with
  | 0, 0, _, _ => exact k_00
  | 0, 1, _, _ => exact k_01
  | 0, 2, _, _ => exact k_02
  | 0, 3, _, _ => exact k_03
  | 0, 4, _, _ => exact k_04
  | 0, 5, _, _ => exact k_05
  | 1, 1, _, _ => exact k_11
  | 1, 2, _, _ => exact k_12
  | 1, 3, _, _ => exact k_13
  | 1, 4, _, _ => exact k_14
  | 1, 5, _, _ => exact k_15
  | 2, 2, _, _ => exact k_22
  | 2, 3, _, _ => exact k_23
  | 2, 4, _, _ => exact k_24
  | 2, 5, _, _ => exact k_25
  | 3, 3, _, _ => exact k_33
  | 3, 4, _, _ => exact k_34
  | 3, 5, _, _ => exact k_35
  | 4, 4, _, _ => exact k_44
  | 4, 5, _, _ => exact k_45
  | 5, 5, _, _ => exact k_55

theorem page : ∀ φ, φ ∈ C6.Lt → ∀ q g, φ.lit q g = φ.lit 0 g := by
  have : ∀ φ, φ ∈ Lt6 → ∀ q g, φ.lit q g = φ.lit 0 g := by
    intro φ h
    simp only [Lt6, List.mem_cons, List.not_mem_nil, or_false] at h
    repeat (rcases h with h | h; · subst h; intro _ _; rfl)
    subst h; intro _ _; rfl
  exact this

/-- Every 3-page drawing of `K_{6,n}` has at least `(n² - 15 n) / 2` crossings. -/
theorem lower_bound (n : Nat) (D : BookDrawing 6 n 3) : n * n ≤ 2 * crossings D + 15 * n := by
  have h : 1 * (n * n) ≤ 2 * 1 * crossings D + 1 * 15 * n := C6.plain_lower 1 1 38050725888 15 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) cap page checks (by decide +kernel) n D
  omega
end BookCrossing.K6
