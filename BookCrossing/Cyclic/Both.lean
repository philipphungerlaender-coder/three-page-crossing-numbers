import BookCrossing.Cyclic.Exact
import BookCrossing.Cyclic.Parts
/-! The inequality for two types in the same gap and the inequality for the diagonal are checked together, because both need the same rows. Every check is divided into three parts. -/
namespace BookCrossing.Cyclic
open BookCrossing BookCrossing.Check
open BookCrossing.Num (okN)

/-- the part of `all3C p k c x y z` in which the last index is on the page `u` -/
noncomputable def all3CP {α : Type} (p : Nat → α → α → α → Bool) (k u : Nat) : Nat → T α k → T α k → T α k → Bool :=
  Nat.rec (motive := fun k => Nat → T α k → T α k → T α k → Bool) (fun _ _ _ _ => true)
    (fun d _ c x y z => Nat.rec (motive := fun _ => Bool) (all3C p d c x.2 y.1 z.1)
      (fun u' _ => Nat.rec (motive := fun _ => Bool) (all3C p d (Nat.add c (Nat.pow 3 d)) x.1 y.2 z.1) (fun _ _ => all3C p d (Nat.add c (Nat.mul 2 (Nat.pow 3 d))) x.1 y.1 z.2) u') u) k
theorem all3C_of {α : Type} (p : Nat → α → α → α → Bool) : ∀ k, 0 < k → ∀ (c : Nat) (x y z : T α k),
    all3CP p k 0 c x y z = true → all3CP p k 1 c x y z = true → all3CP p k 2 c x y z = true → all3C p k c x y z = true
  | k + 1, _, c, x, y, z, h0, h1, h2 => by
    have h0' : all3C p k c x.2 y.1 z.1 = true := h0
    have h1' : all3C p k (Nat.add c (Nat.pow 3 k)) x.1 y.2 z.1 = true := h1
    have h2' : all3C p k (Nat.add c (Nat.mul 2 (Nat.pow 3 k))) x.1 y.1 z.2 = true := h2
    show (all3C p k c x.2 y.1 z.1 && (all3C p k (Nat.add c (Nat.pow 3 k)) x.1 y.2 z.1 && all3C p k (Nat.add c (Nat.mul 2 (Nat.pow 3 k))) x.1 y.1 z.2)) = true
    rw [h0', h1', h2']; rfl
theorem all3C_and {α : Type} (q r : Nat → α → α → α → Bool) : ∀ (k c : Nat) (x y z : T α k), all3C (fun c u v w => and (q c u v w) (r c u v w)) k c x y z = true →
    all3C q k c x y z = true ∧ all3C r k c x y z = true
  | 0, c, x, y, z, h => by
    have h' : (q c x y z && r c x y z) = true := h
    rw [Bool.and_eq_true] at h'; exact h'
  | k + 1, c, x, y, z, h => by
    have h' : (all3C (fun c u v w => and (q c u v w) (r c u v w)) k c x.2 y.1 z.1 && (all3C (fun c u v w => and (q c u v w) (r c u v w)) k (Nat.add c (Nat.pow 3 k)) x.1 y.2 z.1
      && all3C (fun c u v w => and (q c u v w) (r c u v w)) k (Nat.add c (Nat.mul 2 (Nat.pow 3 k))) x.1 y.1 z.2)) = true := h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h'
    have a := all3C_and q r k _ _ _ _ h'.1
    have b := all3C_and q r k _ _ _ _ h'.2.1
    have d := all3C_and q r k _ _ _ _ h'.2.2
    constructor
    · show (all3C q k c x.2 y.1 z.1 && (all3C q k (Nat.add c (Nat.pow 3 k)) x.1 y.2 z.1 && all3C q k (Nat.add c (Nat.mul 2 (Nat.pow 3 k))) x.1 y.1 z.2)) = true
      rw [a.1, b.1, d.1]; rfl
    · show (all3C r k c x.2 y.1 z.1 && (all3C r k (Nat.add c (Nat.pow 3 k)) x.1 y.2 z.1 && all3C r k (Nat.add c (Nat.mul 2 (Nat.pow 3 k))) x.1 y.1 z.2)) = true
      rw [a.2, b.2, d.2]; rfl
/-- forget the second components -/
theorem all3_of_fst {β : Type} (q : Nat → Nat → Nat → Bool) : ∀ (k c : Nat) (x y z : T Nat k) (x' y' z' : T β k),
    all3C (fun _ u v w => q u.1 v.1 w.1) k c (Cert.leaf.zipR (fun a t => (a, t)) k x x') (Cert.leaf.zipR (fun a t => (a, t)) k y y') (Cert.leaf.zipR (fun a t => (a, t)) k z z') = true → all3 q k x y z = true
  | 0, _, _, _, _, _, _, _, h => h
  | k + 1, c, x, y, z, x', y', z', h => by
    have h' : (all3C (fun _ u v w => q u.1 v.1 w.1) k c (Cert.leaf.zipR (fun a t => (a, t)) k x.2 x'.2) (Cert.leaf.zipR (fun a t => (a, t)) k y.1 y'.1) (Cert.leaf.zipR (fun a t => (a, t)) k z.1 z'.1)
      && (all3C (fun _ u v w => q u.1 v.1 w.1) k (Nat.add c (Nat.pow 3 k)) (Cert.leaf.zipR (fun a t => (a, t)) k x.1 x'.1) (Cert.leaf.zipR (fun a t => (a, t)) k y.2 y'.2) (Cert.leaf.zipR (fun a t => (a, t)) k z.1 z'.1)
      && all3C (fun _ u v w => q u.1 v.1 w.1) k (Nat.add c (Nat.mul 2 (Nat.pow 3 k))) (Cert.leaf.zipR (fun a t => (a, t)) k x.1 x'.1) (Cert.leaf.zipR (fun a t => (a, t)) k y.1 y'.1) (Cert.leaf.zipR (fun a t => (a, t)) k z.2 z'.2))) = true := h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h'
    show (all3 q k x.2 y.1 z.1 && (all3 q k x.1 y.2 z.1 && all3 q k x.1 y.1 z.2)) = true
    rw [all3_of_fst q k _ _ _ _ _ _ _ h'.1, all3_of_fst q k _ _ _ _ _ _ _ h'.2.1, all3_of_fst q k _ _ _ _ _ _ _ h'.2.2]; rfl
theorem sub3_zip {β : Type} {k : Nat} (q x y z : Nat) (t : T Nat (k + 3)) (t' : T β (k + 3)) :
    sub3 (α := Nat × β) (k := k) q x y z (Cert.leaf.zipR (fun a t => (a, t)) (k + 3) t t') = Cert.leaf.zipR (fun a t => (a, t)) k (sub3 (k := k) q x y z t) (sub3 (k := k) q x y z t') := by
  unfold sub3
  cases Nat.beq x q <;> cases Nat.beq y q <;> cases Nat.beq z q <;> rfl

namespace CC
variable (C : CC)
noncomputable def bothT (s c : Nat) (u v w : Nat × Int) : Bool :=
  and (okN C.top (Nat.add u.1 (Nat.add v.1 (Nat.add w.1 (C.stat 0))))) (C.dTest s c u v w)
/-- one third of `C.check 0 x y z` and `C.dCheckP K al s x y z` -/
noncomputable def checkQ (K : List CFn) (al : List Int) (s x y z u : Nat) : Bool :=
  all3CP (C.bothT s) C.k u (Nat.add (Nat.add (Nat.mul x (Nat.pow 3 (Nat.add C.k 2))) (Nat.mul y (Nat.pow 3 (Nat.add C.k 1)))) (Nat.mul z (Nat.pow 3 C.k)))
    (sub3 0 x y z (C.dTree K al 0 1 2)) (sub3 1 x y z (C.dTree K al 1 0 2)) (sub3 2 x y z (C.dTree K al 2 0 1))
theorem both_of {K : List CFn} {al : List Int} {s x y z : Nat} (hk : 0 < C.k) (h0 : C.checkQ K al s x y z 0 = true) (h1 : C.checkQ K al s x y z 1 = true) (h2 : C.checkQ K al s x y z 2 = true) :
    C.check 0 x y z = true ∧ C.dCheckP K al s x y z = true := by
  have gen : ∀ q : Nat → Nat × Int → Nat × Int → Nat × Int → Bool, (∀ c u v w, C.bothT s c u v w = and (q c u v w) (C.dTest s c u v w)) → ∀ (o : Nat) (X Y Z : T (Nat × Int) C.k),
      all3CP (C.bothT s) C.k 0 o X Y Z = true → all3CP (C.bothT s) C.k 1 o X Y Z = true → all3CP (C.bothT s) C.k 2 o X Y Z = true → all3C q C.k o X Y Z = true ∧ all3C (C.dTest s) C.k o X Y Z = true := by
    intro q hq o X Y Z a b c
    have h := all3C_of (C.bothT s) C.k hk o X Y Z a b c
    have e : C.bothT s = fun c u v w => and (q c u v w) (C.dTest s c u v w) := by funext c u v w; exact hq c u v w
    rw [e] at h
    exact all3C_and q (C.dTest s) C.k o X Y Z h
  have h := gen (fun _ u v w => okN C.top (Nat.add u.1 (Nat.add v.1 (Nat.add w.1 (C.stat 0))))) (fun _ _ _ _ => rfl) _ _ _ _ h0 h1 h2
  refine ⟨?_, h.2⟩
  have fst : ∀ (q : Nat → Nat → Nat → Bool) (o : Nat) (X Y Z : T Nat C.k) (X' Y' Z' : T Int C.k), all3C (fun _ u v w => q u.1 v.1 w.1) C.k o (Cert.leaf.zipR (fun a t => (a, t)) C.k X X')
      (Cert.leaf.zipR (fun a t => (a, t)) C.k Y Y') (Cert.leaf.zipR (fun a t => (a, t)) C.k Z Z') = true → all3 q C.k X Y Z = true :=
    fun q o X Y Z X' Y' Z' h => all3_of_fst q C.k o X Y Z X' Y' Z' h
  have e : ∀ q q1 q2 r, sub3 (k := C.k) r x y z (C.dTree K al q q1 q2)
      = Cert.leaf.zipR (fun a t => (a, t)) C.k (sub3 (k := C.k) r x y z (C.leaf 0 q q1 q2)) (sub3 (k := C.k) r x y z (tabF C.m (C.dLeaf K al))) := fun q q1 q2 r => sub3_zip r x y z (C.leaf 0 q q1 q2) (tabF C.m (C.dLeaf K al))
  have h3 := h.1
  rw [e, e, e] at h3
  exact fst (fun a b c => okN C.top (Nat.add a (Nat.add b (Nat.add c (C.stat 0))))) _ _ _ _ _ _ _ h3
end CC
end BookCrossing.Cyclic
