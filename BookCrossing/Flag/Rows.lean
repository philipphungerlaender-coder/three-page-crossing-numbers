import BookCrossing.Flag.Terms
/-! Bounds for the values in the tables and for the sums of their products. -/
namespace BookCrossing.Flag
open BookCrossing BookCrossing.Num

theorem dig_lt (X k : Nat) : dig X k < 65536 := Nat.mod_lt _ (by decide)
theorem v3_bound (p : Nat → Nat) (X a b c : Nat) : -32768 ≤ v3 p X a b c ∧ v3 p X a b c ≤ 32768 := by
  have h := dig_lt X (n3 (p a) (p b) (p c))
  unfold v3; omega
theorem v4_bound (p : Nat → Nat) (X a b c d : Nat) : -32768 ≤ v4 p X a b c d ∧ v4 p X a b c d ≤ 32768 := by
  have h := dig_lt X (Nat.add (Nat.mul 27 (p a)) (n3 (p b) (p c) (p d)))
  unfold v4; omega
theorem mul_bound {u v : Int} (hu : -32768 ≤ u ∧ u ≤ 32768) (hv : -32768 ≤ v ∧ v ≤ 32768) : -1073741824 ≤ u * v ∧ u * v ≤ 1073741824 := by
  have h1 : 0 ≤ (32768 - u) * (32768 + v) := Int.mul_nonneg (by omega) (by omega)
  have h2 : 0 ≤ (32768 + u) * (32768 - v) := Int.mul_nonneg (by omega) (by omega)
  have h3 : 0 ≤ (32768 - u) * (32768 - v) := Int.mul_nonneg (by omega) (by omega)
  have h4 : 0 ≤ (32768 + u) * (32768 + v) := Int.mul_nonneg (by omega) (by omega)
  have e1 : (32768 - u) * (32768 + v) = 1073741824 + 32768 * v - 32768 * u - u * v := by grind
  have e2 : (32768 + u) * (32768 - v) = 1073741824 - 32768 * v + 32768 * u - u * v := by grind
  have e3 : (32768 - u) * (32768 - v) = 1073741824 - 32768 * v - 32768 * u + u * v := by grind
  have e4 : (32768 + u) * (32768 + v) = 1073741824 + 32768 * v + 32768 * u + u * v := by grind
  omega
theorem lsum_bound {α : Type} (F : α → Int) (h : ∀ a, -1073741824 ≤ F a ∧ F a ≤ 1073741824) : ∀ L : List α, -(1073741824 * (L.length : Int)) ≤ lsum F L ∧ lsum F L ≤ 1073741824 * (L.length : Int)
  | [] => by simp [lsum]
  | a :: L => by
    have h1 := h a
    have h2 := lsum_bound F h L
    simp only [lsum, List.length_cons, Int.natCast_add]; omega

theorem sq3_bound {T : List (List Nat)} {m : Nat} (hT : T.length ≤ m) (p : Nat → Nat) (g a b c g' a' b' c' : Nat) :
    -(1073741824 * (m : Int)) ≤ sq3 T p g a b c g' a' b' c' ∧ sq3 T p g a b c g' a' b' c' ≤ 1073741824 * (m : Int) := by
  have h := lsum_bound (fun R => v3 p (ent R g) a b c * v3 p (ent R g') a' b' c') (fun R => mul_bound (v3_bound _ _ _ _ _) (v3_bound _ _ _ _ _)) T
  unfold sq3; omega
theorem sq4_bound {T : List (List Nat)} {m : Nat} (hT : T.length ≤ m) (p : Nat → Nat) (g a b c d g' a' b' c' d' : Nat) :
    -(1073741824 * (m : Int)) ≤ sq4 T p g a b c d g' a' b' c' d' ∧ sq4 T p g a b c d g' a' b' c' d' ≤ 1073741824 * (m : Int) := by
  have h := lsum_bound (fun R => v4 p (ent R g) a b c d * v4 p (ent R g') a' b' c' d') (fun R => mul_bound (v4_bound _ _ _ _ _ _) (v4_bound _ _ _ _ _ _)) T
  unfold sq4; omega
end BookCrossing.Flag
