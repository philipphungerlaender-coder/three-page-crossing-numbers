import BookCrossing.K5.Exact
import BookCrossing.K5.Core
/-! The 3-page crossing number of `K_{5,n}` for all large `n` -/
namespace BookCrossing.K5

/-- For all sufficiently large `n` the 3-page crossing number of `K_{5,n}` is `formula n`. -/
theorem crossing_number_K5n_large : ∃ N : Nat, ∀ n c : Nat, N ≤ n → IsBookCrossingNumber 5 n 3 c → (c : Int) = formula n :=
  exact_of_core core_large
end BookCrossing.K5
