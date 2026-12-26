import BookCrossing.Cyclic.Eval
/-! The check for one distance and one pattern in three parts. Every part is evaluated on its own, so the kernel needs less memory. -/
namespace BookCrossing.Cyclic
open BookCrossing BookCrossing.Check
open BookCrossing.Num (okN)

/-- the part of `all3 p k a b c` in which the last index is on the page `u` -/
noncomputable def all3P {α : Type} (p : α → α → α → Bool) (k u : Nat) : T α k → T α k → T α k → Bool :=
  Nat.rec (motive := fun k => T α k → T α k → T α k → Bool) (fun _ _ _ => true)
    (fun d _ a b c => Nat.rec (motive := fun _ => Bool) (all3 p d a.2 b.1 c.1)
      (fun u' _ => Nat.rec (motive := fun _ => Bool) (all3 p d a.1 b.2 c.1) (fun _ _ => all3 p d a.1 b.1 c.2) u') u) k

theorem all3_of {α : Type} (p : α → α → α → Bool) : ∀ k, 0 < k → ∀ a b c : T α k,
    all3P p k 0 a b c = true → all3P p k 1 a b c = true → all3P p k 2 a b c = true → all3 p k a b c = true
  | k + 1, _, a, b, c, h0, h1, h2 => by
    have h0' : all3 p k a.2 b.1 c.1 = true := h0
    have h1' : all3 p k a.1 b.2 c.1 = true := h1
    have h2' : all3 p k a.1 b.1 c.2 = true := h2
    show (all3 p k a.2 b.1 c.1 && (all3 p k a.1 b.2 c.1 && all3 p k a.1 b.1 c.2)) = true
    rw [h0', h1', h2']; rfl

namespace CC
variable (C : CC)
/-- one third of `C.check d x y z`: one more a-vertex is on the page `u` -/
noncomputable def checkP (d x y z u : Nat) : Bool :=
  all3P (fun a b c => okN C.top (Nat.add a (Nat.add b (Nat.add c (C.stat d))))) C.k u
    (sub3 0 x y z (C.leaf d 0 1 2)) (sub3 1 x y z (C.leaf d 1 0 2)) (sub3 2 x y z (C.leaf d 2 0 1))
theorem check_of {d x y z : Nat} (hk : 0 < C.k) (h0 : C.checkP d x y z 0 = true) (h1 : C.checkP d x y z 1 = true)
    (h2 : C.checkP d x y z 2 = true) : C.check d x y z = true :=
  all3_of _ _ hk _ _ _ h0 h1 h2
end CC
end BookCrossing.Cyclic
