import BookCrossing.K7.Exact
import BookCrossing.K7.Core
/-! The 3-page crossing number of `K_{7,n}` for all large `n` -/
namespace BookCrossing.K7

/-- For all sufficiently large `n` the 3-page crossing number of `K_{7,n}` is `formula n`. -/
theorem crossing_number_K7n_large : ∃ N : Nat, ∀ n c : Nat, N ≤ n → IsBookCrossingNumber 7 n 3 c → (c : Int) = formula n :=
  exact_of_core core_large
end BookCrossing.K7
