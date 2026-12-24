import BookCrossing.Check.Sound
import BookCrossing.Sums
/-! Types of b-vertices (gap and page function) and the number of crossings that two of them force. -/
namespace BookCrossing.Check
open BookCrossing
open BookCrossing.Num (K sumN cnt sumN_comm sumN_congr)

/-! ### The crossing predicate -/
theorem blt_eq (a b : Nat) : Nat.blt a b = decide (a < b) := by
  by_cases h : a < b
  · rw [decide_eq_true h]; exact Nat.ble_eq_true_of_le h
  · rw [decide_eq_false h, Bool.eq_false_iff]; intro h2; exact h (Nat.le_of_ble_eq_true h2)
theorem ble_eq (a b : Nat) : Nat.ble a b = decide (a ≤ b) := by
  by_cases h : a ≤ b
  · rw [decide_eq_true h]; exact Nat.ble_eq_true_of_le h
  · rw [decide_eq_false h, Bool.eq_false_iff]; intro h2; exact h (Nat.le_of_ble_eq_true h2)
theorem beq_eq (a b : Nat) : Nat.beq a b = decide (a = b) := by
  by_cases h : a = b
  · subst h; rw [decide_eq_true rfl]; exact Nat.beq_refl a
  · rw [decide_eq_false h, Bool.eq_false_iff]; intro h2; exact h (Nat.eq_of_beq_eq_true h2)
theorem K_iff (g h i j : Nat) : K g h i j = true ↔
    (i < g ∧ i < j ∧ j < g) ∨ (g ≤ i ∧ i ≠ j ∧ ((h ≤ i ∧ ¬ (g ≤ j ∧ j < i)) ∨ (i < h ∧ g ≤ j ∧ j < i))) := by
  unfold K
  rw [blt_eq, blt_eq, blt_eq, blt_eq, ble_eq, ble_eq, beq_eq]
  by_cases a : i < g
  · simp [a]; omega
  · have a' : g ≤ i := by omega
    by_cases b : i = j
    · simp [b]
    · by_cases c : h ≤ i <;> by_cases d : g ≤ j <;> by_cases e : j < i <;> simp [a, a', b, c, d, e] <;> omega
/-- the gap after the last a-vertex is the same as the gap before the first one -/
theorem K_wrap1 (m g i j : Nat) (hi : i < m) : K g m i j = K 0 g j i := by
  rw [Bool.eq_iff_iff, K_iff, K_iff]; omega
theorem K_wrap2 (m i j : Nat) (hi : i < m) (hj : j < m) : K m m i j = K 0 0 i j := by
  rw [Bool.eq_iff_iff, K_iff, K_iff]; omega

theorem cnt_wrap1 (m g : Nat) (f f' : Nat → Nat) : cnt m g m f f' = cnt m 0 g f' f := by
  simp only [cnt]
  rw [sumN_comm]
  apply sumN_congr; intro j _
  apply sumN_congr; intro i hi
  rw [K_wrap1 m g i j hi, show (f i == f' j) = (f' j == f i) from BEq.comm]
theorem cnt_wrap2 (m : Nat) (f f' : Nat → Nat) : cnt m m m f f' = cnt m 0 0 f f' := by
  simp only [cnt]
  apply sumN_congr; intro i hi
  apply sumN_congr; intro j hj
  rw [K_wrap2 m i j hi hj]

/-! ### Types -/
/-- the type of a b-vertex: its gap and the pages of its edges -/
structure Ty (m : Nat) where
  g : Fin m
  f : Fin m → Fin 3

namespace Ty
variable {m : Nat}
/-- page function on natural numbers -/
def fn (x : Ty m) : Nat → Nat := fun i => if h : i < m then (x.f ⟨i, h⟩).val else 0
theorem fn_lt (x : Ty m) (i : Nat) (hi : i < m) : x.fn i < 3 := by
  simp only [fn, dite_eq_left hi]; exact Fin.isLt _

/-- the least number of crossings between the edges at two vertices of the types `x` and `y` -/
def co (x y : Ty m) : Nat :=
  if x.g.val < y.g.val then cnt m x.g y.g x.fn y.fn
  else if y.g.val < x.g.val then cnt m y.g x.g y.fn x.fn
  else min (cnt m x.g x.g x.fn y.fn) (cnt m x.g x.g y.fn x.fn)

theorem co_symm (x y : Ty m) : co x y = co y x := by
  unfold co
  rcases Nat.lt_trichotomy x.g.val y.g.val with h | h | h
  · rw [ite_eq_left h, ite_eq_right (Nat.not_lt_of_lt h), ite_eq_left h]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), h, Nat.min_comm]
  · rw [ite_eq_right (Nat.not_lt_of_lt h), ite_eq_left h, ite_eq_left h]
end Ty

theorem PT_comm (m g : Nat) (f : Nat → Nat) (h : Nat) (f' : Nat → Nat) : ∀ L, PT m g f h f' L = PT m h f' g f L
  | [] => rfl
  | φ :: L => by simp only [PT, PT_comm m g f h f' L, Int.mul_comm (φ.val m g f)]
theorem PS_comm (m g : Nat) (f : Nat → Nat) (h : Nat) (f' : Nat → Nat) : ∀ L, PS m g f h f' L = PS m h f' g f L
  | [] => rfl
  | φ :: L => by simp only [PS, PS_comm m g f h f' L, Int.mul_comm (φ.dif m g f 0 1), Int.mul_comm (φ.dif m g f 0 2), Int.mul_comm (φ.dif m g f 1 2)]

theorem dsum_PT {m : Nat} (T : List (Ty m)) : ∀ L : List Fn, 0 ≤ dsum (fun x y => PT m x.g x.fn y.g y.fn L) T
  | [] => by simp only [PT]; rw [dsum_const]; simp
  | φ :: L => by
    simp only [PT]
    rw [dsum_add (fun x y : Ty m => (φ.e : Int) * (φ.val m x.g x.fn * φ.val m y.g y.fn)) (fun x y => PT m x.g x.fn y.g y.fn L)]
    exact Int.add_nonneg (dsum_sq φ.e (fun x : Ty m => φ.val m x.g x.fn) T) (dsum_PT T L)
theorem dsum_PS {m : Nat} (T : List (Ty m)) : ∀ L : List Fn, 0 ≤ dsum (fun x y => PS m x.g x.fn y.g y.fn L) T
  | [] => by simp only [PS]; rw [dsum_const]; simp
  | φ :: L => by
    simp only [PS, Int.mul_add]
    rw [dsum_add (fun x y : Ty m => (φ.e : Int) * (φ.dif m x.g x.fn 0 1 * φ.dif m y.g y.fn 0 1) + ((φ.e : Int) * (φ.dif m x.g x.fn 0 2 * φ.dif m y.g y.fn 0 2) + (φ.e : Int) * (φ.dif m x.g x.fn 1 2 * φ.dif m y.g y.fn 1 2))) (fun x y => PS m x.g x.fn y.g y.fn L),
      dsum_add (fun x y : Ty m => (φ.e : Int) * (φ.dif m x.g x.fn 0 1 * φ.dif m y.g y.fn 0 1)) (fun x y => (φ.e : Int) * (φ.dif m x.g x.fn 0 2 * φ.dif m y.g y.fn 0 2) + (φ.e : Int) * (φ.dif m x.g x.fn 1 2 * φ.dif m y.g y.fn 1 2)),
      dsum_add (fun x y : Ty m => (φ.e : Int) * (φ.dif m x.g x.fn 0 2 * φ.dif m y.g y.fn 0 2)) (fun x y => (φ.e : Int) * (φ.dif m x.g x.fn 1 2 * φ.dif m y.g y.fn 1 2))]
    exact Int.add_nonneg (Int.add_nonneg (dsum_sq φ.e (fun x : Ty m => φ.dif m x.g x.fn 0 1) T) (Int.add_nonneg (dsum_sq φ.e (fun x : Ty m => φ.dif m x.g x.fn 0 2) T) (dsum_sq φ.e (fun x : Ty m => φ.dif m x.g x.fn 1 2) T))) (dsum_PS T L)

namespace Cert
variable (C : Cert)
/-- the form on types -/
def Q (x y : Ty C.m) : Int := C.P x.g x.fn y.g y.fn
theorem Q_comm (x y : Ty C.m) : C.Q x y = C.Q y x := by simp only [Q, P]; rw [PT_comm, PS_comm]
theorem dsum_Q (T : List (Ty C.m)) : 0 ≤ dsum C.Q T := by
  show 0 ≤ dsum (fun x y : Ty C.m => PT C.m x.g x.fn y.g y.fn C.Lt + PS C.m x.g x.fn y.g y.fn C.Ls) T
  rw [dsum_add]
  exact Int.add_nonneg (dsum_PT T C.Lt) (dsum_PS T C.Ls)

/-- An inequality for ordered pairs of gaps extends to all pairs of types. -/
theorem ext_pairs (R : Ty C.m → Ty C.m → Prop) (sym : ∀ x y, R x y → R y x) (E : Ty C.m → Ty C.m → Int) (Esym : ∀ x y, E x y = E y x)
    (H : ∀ x y : Ty C.m, x.g.val ≤ y.g.val → R x y → (C.lam : Int) + C.Q x y ≤ C.M * (cnt C.m x.g y.g x.fn y.fn : Int) + E x y)
    (H' : ∀ x y : Ty C.m, x.g.val = y.g.val → R x y → (C.lam : Int) + C.Q x y ≤ C.M * (cnt C.m x.g y.g x.fn y.fn : Int) + E x y) (x y : Ty C.m) (hR : R x y) :
    (C.lam : Int) + C.Q x y ≤ C.M * (Ty.co x y : Int) + E x y := by
  unfold Ty.co
  rcases Nat.lt_trichotomy x.g.val y.g.val with h | h | h
  · rw [ite_eq_left h]; exact H x y (Nat.le_of_lt h) hR
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have h1 := H' x y h hR
    have h2 := H' y x h.symm (sym x y hR)
    rw [← h] at h1 h2
    rw [Q_comm C y x, Esym y x] at h2
    rcases Nat.le_total (cnt C.m x.g x.g x.fn y.fn) (cnt C.m x.g x.g y.fn x.fn) with h3 | h3
    · rw [Nat.min_eq_left h3]; exact h1
    · rw [Nat.min_eq_right h3]; exact h2
  · rw [ite_eq_right (by omega), ite_eq_left h]
    have := H y x (Nat.le_of_lt h) (sym x y hR)
    rw [Q_comm C y x, Esym y x] at this; exact this

theorem all_pairs (hc : C.cap 0 = true) (hT : ∀ φ, φ ∈ C.Lt → ∀ q g, φ.lit q g = φ.lit 0 g) (H : ∀ g h, g ≤ h → h < C.m → C.check g h = true) (x y : Ty C.m) :
    (C.lam : Int) + C.Q x y ≤ C.M * (Ty.co x y : Int) := by
  have key : ∀ x y : Ty C.m, x.g.val ≤ y.g.val → True → (C.lam : Int) + C.Q x y ≤ C.M * (cnt C.m x.g y.g x.fn y.fn : Int) + 0 := by
    intro x y h _
    have := C.check_sound hc hT (H x.g y.g h y.g.isLt) x.fn y.fn x.fn_lt y.fn_lt
    rw [Int.add_zero]; exact this
  have := C.ext_pairs (fun _ _ => True) (fun _ _ _ => trivial) (fun _ _ => 0) (fun _ _ => rfl) key (fun x y h hR => key x y (Nat.le_of_eq h) hR) x y trivial
  rw [Int.add_zero] at this; exact this

/-- lower bound for the sum over all ordered pairs of a list of types -/
theorem quad_bound (H : ∀ x y : Ty C.m, (C.lam : Int) + C.Q x y ≤ C.M * (Ty.co x y : Int)) (T : List (Ty C.m)) :
    (C.lam : Int) * (T.length * T.length) ≤ C.M * dsum (fun x y => (Ty.co x y : Int)) T := by
  have h1 := dsum_mono (L := T) fun x _ y _ => H x y
  rw [dsum_add (fun _ _ => (C.lam : Int)) C.Q, dsum_const, dsum_smul] at h1
  have h2 := C.dsum_Q T
  omega
end Cert
end BookCrossing.Check
