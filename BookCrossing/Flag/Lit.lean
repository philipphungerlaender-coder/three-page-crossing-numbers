import Lean.Elab.Command
import Lean.Meta.Eval
import BookCrossing.Flag.Eval
/-! `literal n := t by t'` evaluates the table `t'`, defines `n` as the result (long numbers in parts) and proves `n.eq : t = n` in the kernel.
The functions `val…` compute the same numbers as `gram3`, `gram4`, `symA`, `symB` in a faster way; nothing has to be proved about them, because the kernel checks the result. -/
namespace BookCrossing.Flag
open BookCrossing BookCrossing.Num

/-! ## Values -/
def valSprd (s X n : Nat) : Nat := Id.run do
  let mut r := 0
  for i in [0:n] do r := (r <<< s) + dig X (n - 1 - i)
  return r
def valOn (s n : Nat) : Nat := Id.run do
  let mut r := 0
  for _ in [0:n] do r := (r <<< s) + 1
  return r
/-- all products for the places `g` in `L` and `g'` in `L'` of two further vertices with `m` choices of their pages -/
def valGram (L L' : List Nat) (m : Nat) (T : List (List Nat)) : List (List Nat) := Id.run do
  let rows := T.toArray.map fun R => R.toArray
  let Q := rows.map fun R => R.map fun X => valSprd 48 X m
  let o := valOn 48 m
  let o' := valOn (48 * m) m
  let c := (Kg + rows.size * 1073741824) * valOn 48 (m * m)
  L.map fun g =>
    let P := rows.map fun R => valSprd (48 * m) R[g]! m
    let sp := P.foldl (· + ·) 0
    L'.map fun g' => Id.run do
      let sq := Q.foldl (fun a R => a + R[g']!) 0
      let mut s := c
      for i in [0:rows.size] do s := s + P[i]! * Q[i]![g']!
      return s - 32768 * (sp * o + o' * sq)
def val3 (T : List (List Nat)) : List (List Nat) := valGram gap_5 gap_5 27 T
def val4 (T : List (List Nat)) : List (List Nat) := valGram gap_5 gap_5 81 T
def valMk : List Nat → Nat
  | [] => msk
  | i :: L => let X := valMk L; jo (sp i) X X X
def valRun (S : List Step) (a b c X : Nat) : Nat := S.foldl (fun X s => match s with
  | .f i e M => fr a b c i e (valMk M) X
  | .m i j M => fr 0 1 2 i j (valMk M) X) X
/-- the rows `g` and `rfl12 g` of the table for both directions and the gaps in `L`; with a gap, `L` also contains its number for the opposite direction -/
def valA (T : List (List Nat)) (g : Nat) (L : List Nat) : List (List Nat) :=
  let G := (valGram [g, rfl12 g] L 81 T).toArray.map List.toArray
  let e := fun i g' => G[i]![L.idxOf g']!
  [0, 1].map fun i => L.map fun g' => e i g' + valRun sSame 0 2 1 (e i g') + (valRun sRef 0 1 2 (e (1 - i) (rfl12 g')) + valRun sRef 0 2 1 (e (1 - i) (rfl12 g')))
def valB (T : List (List Nat)) (g : Nat) (L : List Nat) : List (List Nat) :=
  let G := (valGram [g, rfl12 g] L 81 T).toArray.map List.toArray
  let e := fun i g' => G[i]![L.idxOf g']!
  let c := 2 * Kg * valOn 48 6561
  [0, 1].map fun i => L.map fun g' => e i g' + valRun sRef 1 0 2 (e (1 - i) (rfl12 g')) + c

/-! ## The command -/
/-- a number from its parts of `w` bits, for the evaluation in the kernel -/
noncomputable def jn (w : Nat) (L : List Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun c _ ih => Nat.add c (Nat.shiftLeft ih w)) L
/-- parts of 81 digits with 48 bits; tools that write or read the proof in decimal form are slow for very long numbers -/
def cutW : Nat := 3888
partial def cutL (n : Nat) : List Nat := if n < 2 ^ cutW then [n] else n % 2 ^ cutW :: cutL (n >>> cutW)
def eqL : List Nat → List Nat → Bool
  | [], [] => true
  | a :: l, b :: m => Nat.beq a b && eqL l m
  | _, _ => false
def eqLL : List (List Nat) → List (List Nat) → Bool
  | [], [] => true
  | a :: l, b :: m => eqL a b && eqLL l m
  | _, _ => false
theorem eqL_eq : ∀ l m, eqL l m = true → l = m
  | [], [], _ => rfl
  | a :: l, b :: m, h => by
    simp only [eqL, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, eqL_eq l m h.2]
theorem eqLL_eq : ∀ l m, eqLL l m = true → l = m
  | [], [], _ => rfl
  | a :: l, b :: m, h => by
    simp only [eqLL, Bool.and_eq_true] at h
    rw [eqL_eq a b h.1, eqLL_eq l m h.2]
open Lean Elab Command Meta
private def tabTy : Expr := mkApp (mkConst ``List [.zero]) (mkApp (mkConst ``List [.zero]) (mkConst ``Nat))
private unsafe def evalTabU (e : Expr) : TermElabM (List (List Nat)) := evalExpr (List (List Nat)) tabTy e
@[implemented_by evalTabU] private opaque evalTab (e : Expr) : TermElabM (List (List Nat))
private def lst (ty : Expr) (l : List Expr) : Expr := l.foldr (fun a b => mkApp3 (mkConst ``List.cons [.zero]) ty a b) (mkApp (mkConst ``List.nil [.zero]) ty)
private def num (n : Nat) : Expr := match cutL n with
  | [a] => mkRawNatLit a
  | l => mkApp2 (mkConst ``jn) (mkRawNatLit cutW) (lst (mkConst ``Nat) (l.map mkRawNatLit))
elab "literal " n:ident " := " t:term " by " t':term : command => liftTermElabM do
  let e ← instantiateMVars (← Term.elabTermEnsuringType t tabTy)
  let e' ← instantiateMVars (← Term.elabTermEnsuringType t' tabTy)
  let v ← evalTab e'
  let v := lst (mkApp (mkConst ``List [.zero]) (mkConst ``Nat)) (v.map fun l => lst (mkConst ``Nat) (l.map num))
  let name := (← getCurrNamespace) ++ n.getId
  addDecl (.defnDecl { name, levelParams := [], type := tabTy, value := v, hints := .abbrev, safety := .safe })
  let ty := mkApp3 (mkConst ``Eq [Level.one]) tabTy e (mkConst name)
  let prf := mkApp3 (mkConst ``eqLL_eq) e (mkConst name) (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
  addDecl (.thmDecl { name := name ++ `eq, levelParams := [], type := ty, value := prf })
end BookCrossing.Flag
