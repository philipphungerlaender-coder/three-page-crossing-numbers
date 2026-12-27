import BookCrossing.Cyclic.Lower
/-! Lower bounds with a constant error term. The functions that do not depend on the gap are shifted by constants, so that the diagonal terms are paid for by the squares. -/
namespace BookCrossing.Cyclic
open BookCrossing BookCrossing.Check

/-! ### Sums over lists -/
theorem lsum_nonneg {ι : Type} {F : ι → Int} : ∀ {L : List ι}, (∀ a, a ∈ L → 0 ≤ F a) → 0 ≤ lsum F L
  | [], _ => Int.le_refl _
  | a :: L, h => by
    have h1 := h a (by simp)
    have h2 := lsum_nonneg (L := L) fun b hb => h b (by simp [hb])
    simp only [lsum]; omega
theorem le_lsum {ι : Type} {F : ι → Int} : ∀ {L : List ι}, (∀ a, a ∈ L → 0 ≤ F a) → ∀ {x : ι}, x ∈ L → F x ≤ lsum F L
  | [], _, _, hx => by simp at hx
  | a :: L, h, x, hx => by
    have h1 := h a (by simp)
    have h2 := lsum_nonneg (L := L) fun b hb => h b (by simp [hb])
    simp only [lsum]
    rcases List.mem_cons.mp hx with e | e
    · subst e; omega
    · have := le_lsum (fun b hb => h b (by simp [hb])) e; omega
theorem lsum_sub {ι : Type} (F G : ι → Int) (L : List ι) : lsum (fun a => F a - G a) L = lsum F L - lsum G L := by
  have h := lsum_add (fun a => F a - G a) G L
  rw [lsum_ext fun a => Int.sub_add_cancel (F a) (G a)] at h; omega

namespace CC
variable (C : CC)
/-- value on a type of a function that does not depend on the gap -/
def val (φ : CFn) (f : Nat → Nat) : Int := vT C.b C.m φ.o (φ.lit 0) f
/-- `∑ e a v` for the shifts `a` -/
def lin (f : Nat → Nat) : List CFn → List Int → Int
  | φ :: K, a :: L => (φ.e : Int) * (a * C.val φ f) + lin f K L
  | _, _ => 0
/-- `∑ e a ^ 2` for the shifts `a` -/
def off : List CFn → List Int → Int
  | φ :: K, a :: L => (φ.e : Int) * (a * a) + off K L
  | _, _ => 0

variable {C}
theorem dsum_val (φ : CFn) (T : List (Ty C.m)) : dsum (fun x y : Ty C.m => formT C.b C.m (rel x) (rel y) (φ.it 0 0)) T = (φ.e : Int) * (lsum (fun x => C.val φ (rel x)) T * lsum (fun x => C.val φ (rel x)) T) := by
  show dsum (fun x y : Ty C.m => (φ.e : Int) * (C.val φ (rel x) * C.val φ (rel y))) T = _
  rw [dsum_smul, dsum, lsum_mul]
theorem sq_shift (e : Nat) (S a : Int) : 0 ≤ (e : Int) * (S * S) + 2 * ((e : Int) * (a * S)) + (e : Int) * (a * a) := by
  have h : (e : Int) * (S * S) + 2 * ((e : Int) * (a * S)) + (e : Int) * (a * a) = e * ((S + a) * (S + a)) := by grind
  rw [h]; exact Int.mul_nonneg (Int.natCast_nonneg e) (mul_self_nonneg _)

/-- completed squares -/
theorem squares (T : List (Ty C.m)) : ∀ (K : List CFn) (L : List Int),
    0 ≤ dsum (fun x y : Ty C.m => lsum (fun φ => formT C.b C.m (rel x) (rel y) (φ.it 0 0)) K) T + 2 * lsum (fun x => C.lin (rel x) K L) T + off K L
  | [], L => by
    have h1 : ∀ x : Ty C.m, C.lin (rel x) [] L = 0 := fun x => by cases L <;> rfl
    have h2 : off [] L = 0 := by cases L <;> rfl
    simp only [lsum, h1, h2]; rw [dsum_const, lsum_const]; simp
  | φ :: K, [] => by
    have ih := squares T K []
    have h1 : ∀ (K : List CFn) (x : Ty C.m), C.lin (rel x) K [] = 0 := fun K x => by cases K <;> rfl
    have h2 : ∀ K : List CFn, off K [] = 0 := fun K => by cases K <;> rfl
    simp only [h1, h2] at ih ⊢
    simp only [lsum]
    rw [dsum_add (fun x y : Ty C.m => formT C.b C.m (rel x) (rel y) (φ.it 0 0)) fun x y => lsum (fun φ => formT C.b C.m (rel x) (rel y) (φ.it 0 0)) K, dsum_val]
    have h3 : 0 ≤ (φ.e : Int) * (lsum (fun x => C.val φ (rel x)) T * lsum (fun x => C.val φ (rel x)) T) := Int.mul_nonneg (Int.natCast_nonneg _) (mul_self_nonneg _)
    omega
  | φ :: K, a :: L => by
    have ih := squares T K L
    simp only [lsum, lin, off]
    rw [dsum_add (fun x y : Ty C.m => formT C.b C.m (rel x) (rel y) (φ.it 0 0)) fun x y => lsum (fun φ => formT C.b C.m (rel x) (rel y) (φ.it 0 0)) K, dsum_val,
      lsum_add (fun x : Ty C.m => (φ.e : Int) * (a * C.val φ (rel x))) fun x => C.lin (rel x) K L, lsum_smul, lsum_smul]
    have h := sq_shift φ.e (lsum (fun x => C.val φ (rel x)) T) a
    omega

/-- the functions that do not depend on the gap contribute at most the whole form -/
theorem dsum_P_ge (T : List (Ty C.m)) : dsum (fun x y : Ty C.m => lsum (fun φ => formT C.b C.m (rel x) (rel y) (φ.it 0 0)) C.kT) T ≤ dsum C.P T := by
  have e : C.P = fun x y : Ty C.m => lsum (formT C.b C.m (rel x) (rel y)) (C.its C.rT [] x.g y.g) + (lsum (fun φ => formT C.b C.m (rel x) (rel y) (φ.it 0 0)) C.kT + lsum (formS C.b C.m (rel x) (rel y)) (C.its C.rS C.kS x.g y.g)) := by
    funext x y
    show lsum (formT C.b C.m (rel x) (rel y)) (C.its C.rT C.kT x.g y.g) + lsum (formS C.b C.m (rel x) (rel y)) (C.its C.rS C.kS x.g y.g) = _
    rw [lsum_its _ C.rT C.kT, lsum_its _ C.rT []]; simp only [lsum]; omega
  rw [e, dsum_add, dsum_add fun x y : Ty C.m => lsum (fun φ => formT C.b C.m (rel x) (rel y) (φ.it 0 0)) C.kT]
  have h1 : 0 ≤ dsum (fun x y : Ty C.m => lsum (formT C.b C.m (rel x) (rel y)) (C.its C.rT [] x.g y.g)) T :=
    dsum_its (formT C.b C.m) _ _ T fun φ r => dsum_sq φ.e (fun x : Ty C.m => vT C.b C.m φ.o (φ.lit (r x.g)) (rel x)) T
  have h2 : 0 ≤ dsum (fun x y : Ty C.m => lsum (formS C.b C.m (rel x) (rel y)) (C.its C.rS C.kS x.g y.g)) T := by
    refine dsum_its (formS C.b C.m) _ _ T fun φ r => ?_
    show 0 ≤ dsum (fun x y : Ty C.m => (φ.e : Int) * (vS C.b C.m (φ.lit (r x.g)) (rel x) 0 1 * vS C.b C.m (φ.lit (r y.g)) (rel y) 0 1) + ((φ.e : Int) * (vS C.b C.m (φ.lit (r x.g)) (rel x) 0 2 * vS C.b C.m (φ.lit (r y.g)) (rel y) 0 2)
      + (φ.e : Int) * (vS C.b C.m (φ.lit (r x.g)) (rel x) 1 2 * vS C.b C.m (φ.lit (r y.g)) (rel y) 1 2))) T
    rw [dsum_add (fun x y : Ty C.m => (φ.e : Int) * (vS C.b C.m (φ.lit (r x.g)) (rel x) 0 1 * vS C.b C.m (φ.lit (r y.g)) (rel y) 0 1)), dsum_add]
    exact Int.add_nonneg (dsum_sq φ.e (fun x : Ty C.m => vS C.b C.m (φ.lit (r x.g)) (rel x) 0 1) T)
      (Int.add_nonneg (dsum_sq φ.e (fun x : Ty C.m => vS C.b C.m (φ.lit (r x.g)) (rel x) 0 2) T) (dsum_sq φ.e (fun x : Ty C.m => vS C.b C.m (φ.lit (r x.g)) (rel x) 1 2) T))
  omega

end CC
end BookCrossing.Cyclic
