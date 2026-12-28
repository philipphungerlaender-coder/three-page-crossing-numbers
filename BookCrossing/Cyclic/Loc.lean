import BookCrossing.Cyclic.Near
import BookCrossing.Cyclic.Triple
/-!
Lists of types that contain a fixed type (the root) and whose other elements belong to a short list. The lower bound for the number of crossings follows from a quadratic form on the short list.
Every coordinate of the form is an integer `x`, and the sum `z` of a coordinate over a list of types satisfies `0 ≤ (z + a) (z + b)` if the integers `a` and `b` differ by at most 1.
For `a = b` this is a square, for `b = a - 1` it uses that `z` is an integer.
-/
namespace BookCrossing.Cyclic
open BookCrossing BookCrossing.Check
open BookCrossing.Num (sumN sumN_congr)

/-- a coordinate of the form: weight, the two integers `a` and `b`, and the values -/
structure Coo (ι : Type) where
  g : Int
  a : Int
  b : Int
  x : ι → Int
theorem near_prod (z a b : Int) (h : a = b ∨ a = b + 1) : 0 ≤ (z + a) * (z + b) := by
  rcases h with h | h
  · subst h; exact mul_self_nonneg _
  · subst h
    rcases Int.lt_or_le (z + b) 0 with h | h
    · have h1 : 0 ≤ -(z + b) := by omega
      have h2 : 0 ≤ -(z + (b + 1)) := by omega
      have h3 := Int.mul_nonneg h2 h1
      rwa [Int.neg_mul_neg] at h3
    · exact Int.mul_nonneg (by omega) h
theorem dsum_two {ι : Type} (x y : ι → Int) (J : List ι) : dsum (fun i j => x i * y j) J = lsum x J * lsum y J := by
  unfold dsum
  rw [lsum_ext (fun i => lsum_smul (x i) y J) J, lsum_smul_right]
/-- the sum of the form over all ordered pairs -/
theorem dsum_coo {ι : Type} (J : List ι) : ∀ G : List (Coo ι), dsum (fun i j => lsum (fun r : Coo ι => r.g * (r.x i * r.x j)) G) J = lsum (fun r => r.g * (lsum r.x J * lsum r.x J)) G
  | [] => by simp only [lsum]; rw [dsum_const]; simp
  | r :: G => by
    simp only [lsum]
    rw [dsum_add (fun i j => r.g * (r.x i * r.x j)) fun i j => lsum (fun r : Coo ι => r.g * (r.x i * r.x j)) G, dsum_smul r.g, dsum_two, dsum_coo J G]
/-- the sum of the linear terms -/
theorem lsum_coo {ι : Type} (J : List ι) : ∀ G : List (Coo ι), lsum (fun i => lsum (fun r : Coo ι => r.g * ((r.a + r.b) * r.x i)) G) J = lsum (fun r => r.g * ((r.a + r.b) * lsum r.x J)) G
  | [] => by simp only [lsum]; rw [lsum_const]; simp
  | r :: G => by
    simp only [lsum]
    rw [lsum_add (fun i => r.g * ((r.a + r.b) * r.x i)), lsum_smul r.g, lsum_smul (r.a + r.b), lsum_coo J G]

/-- `J` is a list of elements with the values `h`, the weights `t` and the costs `c0`, and `co` is the number of crossings of two elements.
The sum of a symmetric function `f` over all ordered pairs, of a linear term `l` and of a constant `c` is not negative. -/
theorem loc_gen {ι : Type} (J : List ι) (co : ι → ι → Int) (c0 t h : ι → Int) (f : ι → ι → Int) (l : ι → Int) (K k B c : Int) (sym : ∀ i j, f i j = f j i) (hf : 0 ≤ dsum f J + lsum l J + c)
    (hp : ∀ i, i ∈ J → ∀ j, j ∈ J → f i j + (h i + h j) ≤ K * co i j)
    (hs : ∀ i, i ∈ J → f i i + l i + B ≤ 2 * (((J.length : Int) - 1) * h i) + 2 * (K * c0 i) + 2 * (k * t i)) :
    B * J.length ≤ 2 * (K * (pairs co J + lsum c0 J)) + 2 * (k * lsum t J) + c := by
  have g1 : pairs (fun i j => f i j + (h i + h j)) J ≤ pairs (fun i j => K * co i j) J := pairs_mono' hp
  rw [pairs_smul] at g1
  have g2 := dsum_eq_pairs (fun i j => f i j + (h i + h j)) (fun i j => by rw [sym i j, Int.add_comm (h i)]) J
  have a1 : dsum (fun i _ => h i) J = J.length * lsum h J := by
    show lsum (fun i => lsum (fun _ => h i) J) J = _
    rw [lsum_ext fun i => lsum_const (h i) J, lsum_smul_right, Int.mul_comm]
  have a2 : dsum (fun _ j => h j) J = J.length * lsum h J := by
    show lsum (fun _ => lsum h J) J = _
    rw [lsum_const, Int.mul_comm]
  have g3 : dsum (fun i j => f i j + (h i + h j)) J = dsum f J + 2 * (J.length * lsum h J) := by
    rw [dsum_add f, dsum_add (fun i _ => h i), a1, a2]; omega
  have g4 : lsum (fun i => f i i + (h i + h i)) J = lsum (fun i => f i i) J + 2 * lsum h J := by
    rw [lsum_add (fun i => f i i), lsum_add h]; omega
  have g5 := lsum_mono hs
  rw [lsum_add (fun i => f i i + l i), lsum_add (fun i => f i i), lsum_const, lsum_add (fun i => 2 * (((J.length : Int) - 1) * h i) + 2 * (K * c0 i)), lsum_add (fun i => 2 * (((J.length : Int) - 1) * h i)),
    lsum_smul, lsum_smul, lsum_smul, lsum_smul, lsum_smul, lsum_smul] at g5
  rw [g3, g4] at g2
  have e1 : ((J.length : Int) - 1) * lsum h J = J.length * lsum h J - lsum h J := by grind
  rw [e1] at g5
  rw [Int.mul_add]
  omega

end BookCrossing.Cyclic
