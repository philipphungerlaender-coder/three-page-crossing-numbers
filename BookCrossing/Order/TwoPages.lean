import BookCrossing.Order.Drawing
/-! # Two pages -/
namespace BookCrossing.Order
open BookCrossing
variable {m n : Nat}

/-- For two pages the lower bound is the Zarankiewicz number, for every order of the vertices. -/
theorem two_pages (D : BookDrawing m n 2) : m / 2 * ((m - 1) / 2) * (n / 2 * ((n - 1) / 2)) ≤ crossings D := by
  by_cases h : 3 ≤ m ∧ 3 ≤ n
  · obtain ⟨K, α, β, hS⟩ := exists_sorted D (by omega) (by omega)
    have h1 := drawing_bound D (p := (m - 1) / 2) (d := (n - 1) / 2 - 1) (by omega) (by omega) hS
    have e1 : (((n - 1) / 2 - 1 : Nat) : Int) + 1 = ((n - 1) / 2 : Nat) := by omega
    have e2 : (((n - 1) / 2 - 1 : Nat) : Int) + 2 = ((n - 1) / 2 : Nat) + 1 := by omega
    rw [e1, e2] at h1
    have e3 : (m : Int) = ((m / 2 : Nat) : Int) + ((m - 1) / 2 : Nat) + 1 := by omega
    have e4 : (n : Int) = ((n / 2 : Nat) : Int) + ((n - 1) / 2 : Nat) + 1 := by omega
    rw [e3, e4] at h1
    generalize m / 2 = x at *
    generalize (m - 1) / 2 = y at *
    generalize n / 2 = z at *
    generalize (n - 1) / 2 = w at *
    have h2 : ((x * y * (z * w) : Nat) : Int) ≤ crossings D := by push_cast; push_cast at h1; grind
    exact Int.ofNat_le.1 h2
  · have : m / 2 * ((m - 1) / 2) = 0 ∨ n / 2 * ((n - 1) / 2) = 0 := by
      by_cases h1 : 3 ≤ m
      · right; rw [show (n - 1) / 2 = 0 by omega]; rfl
      · left; rw [show (m - 1) / 2 = 0 by omega]; rfl
    rcases this with h1 | h1
    · rw [h1]; simp
    · rw [h1]; simp
end BookCrossing.Order
