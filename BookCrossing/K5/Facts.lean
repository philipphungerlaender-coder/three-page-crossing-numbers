import BookCrossing.K5.Symmetry
import BookCrossing.K5.Data1
import BookCrossing.K5.Data2
/-! The digits of the side tables have the intended meaning. -/
namespace BookCrossing.K5
open BookCrossing BookCrossing.Check

/-- digits of a type -/
def dgt (x : Ty 5) : Nat := dig S2.wd 5 (S2.lit x.g.val) x.fn
def testS (x : Ty 5) : Bool := Nat.beq (S2.dS (dgt x)) (Ty.co x x) && (Nat.beq (S2.dV (dgt x)) (Ty.co τ x) && Nat.ble 475136 (S2.dU (dgt x)))
def testO (x : Ty 5) : Bool := bif Nat.beq (dig 1 5 (O5 x.g.val) x.fn) 1 then hit x else true

theorem testS_all : ∀ (g : Fin 5) (a b c d e : Fin 3), testS (mk g a b c d e) = true := by decide +kernel
theorem testO_all : ∀ (g : Fin 5) (a b c d e : Fin 3), testO (mk g a b c d e) = true := by decide +kernel

theorem dS_eq (x : Ty 5) : S2.dS (dgt x) = Ty.co x x := by
  have h := testS_all x.g (x.f 0) (x.f 1) (x.f 2) (x.f 3) (x.f 4)
  rw [← eq_mk x, testS, Bool.and_eq_true] at h
  exact Nat.eq_of_beq_eq_true h.1
theorem dV_eq (x : Ty 5) : S2.dV (dgt x) = Ty.co τ x := by
  have h := testS_all x.g (x.f 0) (x.f 1) (x.f 2) (x.f 3) (x.f 4)
  rw [← eq_mk x, testS, Bool.and_eq_true, Bool.and_eq_true] at h
  exact Nat.eq_of_beq_eq_true h.2.1
theorem dU_ge (x : Ty 5) : 475136 ≤ S2.dU (dgt x) := by
  have h := testS_all x.g (x.f 0) (x.f 1) (x.f 2) (x.f 3) (x.f 4)
  rw [← eq_mk x, testS, Bool.and_eq_true, Bool.and_eq_true] at h
  exact Nat.le_of_ble_eq_true h.2.2
/-- types in the orbit can be mapped to 0|00112 -/
theorem orbit (x : Ty 5) (hx : dig 1 5 (O5 x.g.val) x.fn = 1) : ∃ σ, Inv σ ∧ σ x = τ := by
  have h := testO_all x.g (x.f 0) (x.f 1) (x.f 2) (x.f 3) (x.f 4)
  rw [← eq_mk x, testO, hx] at h
  exact hit_sound h
end BookCrossing.K5
