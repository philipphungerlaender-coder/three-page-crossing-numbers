import BookCrossing.K7.Symmetry
import BookCrossing.K7.Data1
import BookCrossing.K7.Data2
import BookCrossing.Check.Tables
/-! The digits of the side tables have the intended meaning. -/
namespace BookCrossing.K7
open BookCrossing BookCrossing.Check
open BookCrossing.Num (sumN sumN_congr sumN_zero cnt)

/-- digits of a type -/
def dgt (x : Ty 7) : Nat := dig S2.wd 7 (S2.lit x.g.val) x.fn

/-- a test for all types with gap `g`: self-crossings, crossings with `τ`, lower bound for the multiplier -/
noncomputable def testS (g : Nat) : Bool :=
  allT (fun d s a b => Nat.beq (S2.dS d) s && (Nat.beq (S2.dV d) (comb 2 g a b) && Nat.ble 32768 (S2.dU d))) 7
    (S2.tab 7 g) (self3 7 0 0 0 0) (add3 (wL τ g) 7 0) (add3 (wR τ g) 7 0)
theorem testS_all : ∀ g : Fin 7, testS g.val = true := by decide +kernel

theorem digits (x : Ty 7) : S2.dS (dgt x) = Ty.co x x ∧ S2.dV (dgt x) = Ty.co τ x ∧ 32768 ≤ S2.dU (dgt x) := by
  have h := allT_sound _ 7 _ _ _ _ (testS_all x.g) x.fn
  rw [Wide.tab, look3_untab, look3_self3 7 0 0 0 0 x.fn x.fn_lt, look3_add3 _ 7 0 x.fn x.fn_lt, look3_add3 _ 7 0 x.fn x.fn_lt, ← cnt_left, ← cnt_right,
    ← cnt_self 7 x.g.val, Bool.and_eq_true, Bool.and_eq_true] at h
  have z : sumN 7 (fun j => three 0 0 0 (x.fn j)) = 0 := by
    have : ∀ j, j < 7 → three 0 0 0 (x.fn j) = 0 := by intro j _; unfold three; split <;> rfl
    rw [sumN_congr this, sumN_zero]
  have e : Ty.co x x = cnt 7 x.g x.g x.fn x.fn := by
    unfold Ty.co; rw [ite_eq_right (Nat.lt_irrefl _), ite_eq_right (Nat.lt_irrefl _), Nat.min_self]
  refine ⟨?_, ?_, Nat.le_of_ble_eq_true h.2.2⟩
  · rw [e, dgt, Nat.eq_of_beq_eq_true h.1, z]; omega
  · rw [← comb_co, dgt, Nat.eq_of_beq_eq_true h.2.1, Nat.zero_add, Nat.zero_add]; rfl
theorem dS_eq (x : Ty 7) : S2.dS (dgt x) = Ty.co x x := (digits x).1
theorem dV_eq (x : Ty 7) : S2.dV (dgt x) = Ty.co τ x := (digits x).2.1
theorem dU_ge (x : Ty 7) : 32768 ≤ S2.dU (dgt x) := (digits x).2.2

/-- the type with gap `g` and the page function `f` -/
def ofF (g : Fin 7) (f : Nat → Nat) : Ty 7 := ⟨g, fun i => ⟨f i.val % 3, Nat.mod_lt _ (by decide)⟩⟩
theorem ofF_fn (x : Ty 7) : ofF x.g x.fn = x := by
  obtain ⟨g, f⟩ := x
  show (⟨g, _⟩ : Ty 7) = ⟨g, f⟩
  congr 1
  funext i
  apply Fin.ext
  show (if h : i.val < 7 then (f ⟨i.val, h⟩).val else 0) % 3 = (f i).val
  rw [dite_eq_left i.isLt]; exact Nat.mod_eq_of_lt (f i).isLt
/-- a test for all types of the orbit with gap `g` -/
noncomputable def testO (g : Fin 7) : Bool := allD 7 (fun o f => bif Nat.beq o 1 then hit (ofF g f) else true) (untab 1 7 (O7 g.val))
theorem testO_all : ∀ g : Fin 7, testO g = true := by decide +kernel
/-- types in the orbit can be mapped to 2|2001112 -/
theorem orbit (x : Ty 7) (hx : dig 1 7 (O7 x.g.val) x.fn = 1) : ∃ σ, Inv σ ∧ σ x = τ := by
  have h := allD_sound 7 (fun o f => bif Nat.beq o 1 then hit (ofF x.g f) else true) _ (fun o f f' e => by
    have : ofF x.g f = ofF x.g f' := by
      unfold ofF; congr 1; funext i; apply Fin.ext; show f i.val % 3 = f' i.val % 3; rw [e i.val i.isLt]
    rw [this]) (testO_all x.g) x.fn x.fn_lt
  rw [look3_untab, hx, ofF_fn] at h
  exact hit_sound h
end BookCrossing.K7
