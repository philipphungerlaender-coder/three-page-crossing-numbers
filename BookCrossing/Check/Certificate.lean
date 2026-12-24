import BookCrossing.Check.Eval
import BookCrossing.Num.Count
/-! Certificates: lists of functions on one-page types, and the rows that the kernel computes from them. -/
namespace BookCrossing.Check
open BookCrossing
open BookCrossing.Num (W W_pos Wm upd pack join ones expand pack_add pack_smul pack_ones pack_const pack_congr K ind okN sumN)

/-- A function on one-page types with weight `e`: `lit q g` is the packed table for page `q` and gap `g`, one field of `v + 1` bits for every set of a-vertices. -/
structure Fn where
  e : Nat
  v : Nat
  lit : Nat → Nat → Nat

namespace Fn
def w (φ : Fn) : Nat := Nat.succ φ.v
def o (φ : Fn) : Nat := Nat.pow 2 φ.v
/-- value on page `q`, a number below `2 * o` -/
def a (φ : Fn) (m g : Nat) (f : Nat → Nat) (q : Nat) : Nat := fld φ.w m (φ.lit q g) (part f q)
def A (φ : Fn) (m g : Nat) (f : Nat → Nat) : Nat := φ.a m g f 0 + (φ.a m g f 1 + φ.a m g f 2)

/-! packed numbers over all page functions in gap `h` -/
noncomputable def Yq (φ : Fn) (m b h q : Nat) : Nat := ex b φ.w m q (φ.lit q h)
noncomputable def Y (φ : Fn) (m b h : Nat) : Nat := Nat.add (φ.Yq m b h 0) (Nat.add (φ.Yq m b h 1) (φ.Yq m b h 2))
noncomputable def XT (φ : Fn) (m b h : Nat) : Nat := Nat.sub (Nat.mul (Nat.mul 6 φ.o) (ones b m)) (φ.Y m b h)
noncomputable def XS (φ : Fn) (m b h q : Nat) : Nat := Nat.sub (Nat.add (φ.Y m b h) (Nat.mul (Nat.mul 4 φ.o) (ones b m))) (Nat.mul 3 (φ.Yq m b h q))

theorem a_lt (φ : Fn) (m g : Nat) (f : Nat → Nat) (q : Nat) : φ.a m g f q < 2 * φ.o := by
  have h := fld_lt φ.w m (φ.lit q g) (part f q)
  have e : 2 * φ.o = 2 ^ φ.w := by show 2 * 2 ^ φ.v = 2 ^ (φ.v + 1); rw [Nat.pow_succ]; omega
  rw [e]; exact h
theorem A_le (φ : Fn) (m g : Nat) (f : Nat → Nat) : φ.A m g f ≤ 6 * φ.o := by
  have h0 := φ.a_lt m g f 0; have h1 := φ.a_lt m g f 1; have h2 := φ.a_lt m g f 2
  simp only [A]; omega
theorem a_congr (φ : Fn) (m g : Nat) {f f' : Nat → Nat} (h : ∀ i, i < m → f i = f' i) (q : Nat) : φ.a m g f q = φ.a m g f' q :=
  fld_congr _ m _ _ _ fun i hi => by simp only [part, h i hi]
theorem A_congr (φ : Fn) (m g : Nat) {f f' : Nat → Nat} (h : ∀ i, i < m → f i = f' i) : φ.A m g f = φ.A m g f' := by
  simp only [A, a_congr φ m g h]

theorem Yq_eq (φ : Fn) (m b h q : Nat) (hq : q < 3) : φ.Yq m b h q = pack b m fun f => φ.a m h f q := ex_eq b φ.w m _ q hq
theorem Y_eq (φ : Fn) (m b h : Nat) : φ.Y m b h = pack b m fun f => φ.A m h f := by
  show φ.Yq m b h 0 + (φ.Yq m b h 1 + φ.Yq m b h 2) = _
  rw [Yq_eq φ m b h 0 (by decide), Yq_eq φ m b h 1 (by decide), Yq_eq φ m b h 2 (by decide), ← pack_add, ← pack_add]; rfl
end Fn

theorem pack_sub (b d : Nat) (F G : (Nat → Nat) → Nat) (h : ∀ f, G f ≤ F f) : pack b d (fun f => F f - G f) = pack b d F - pack b d G := by
  have e : pack b d F = pack b d (fun f => F f - G f) + pack b d G := by
    rw [← pack_add]; exact pack_congr fun f => by have := h f; omega
  omega

theorem Fn.XT_eq (φ : Fn) (m b h : Nat) : φ.XT m b h = pack b m fun f => 6 * φ.o - φ.A m h f := by
  rw [pack_sub b m (fun _ => 6 * φ.o) (fun f => φ.A m h f) (fun f => φ.A_le m h f), pack_const, ← Fn.Y_eq]; rfl
theorem Fn.XS_eq (φ : Fn) (m b h q : Nat) (hq : q < 3) : φ.XS m b h q = pack b m fun f => φ.A m h f + 4 * φ.o - 3 * φ.a m h f q := by
  rw [pack_sub b m (fun f => φ.A m h f + 4 * φ.o) (fun f => 3 * φ.a m h f q) (fun f => ?_), pack_add, pack_const, pack_smul, ← Fn.Y_eq, ← Fn.Yq_eq φ m b h q hq]; rfl
  have h0 := φ.a_lt m h f 0; have h1 := φ.a_lt m h f 1; have h2 := φ.a_lt m h f 2
  simp only [Fn.A]
  match q, hq with
  | 0, _ => omega
  | 1, _ => omega
  | 2, _ => omega

/-! ### Rows -/
/-- the table of `S ↦ ∑ i ∈ S, w i` -/
noncomputable def addR (w : Nat → Nat) (d : Nat) : Nat → T Nat d :=
  Nat.rec (motive := fun d => Nat → T Nat d) (fun a => a) (fun d ih a => (ih a, ih (Nat.add a (w d)))) d
/-- packed row of the edge to `a i` against all edges on page `q` -/
def rowK (m b g h q i : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => Nat.add (rowK m b g h q i j) (bif K g h i j then expand b q m (ind m j) else 0)

noncomputable def sumY (m b h : Nat) (L : List Fn) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun φ _ ih => Nat.add (Nat.mul (Nat.mul (Nat.mul 3 φ.o) φ.e) (φ.Y m b h)) ih) L
/-- `∑ e o ^ 2` -/
def wsum : List Fn → Nat
  | [] => 0
  | φ :: L => Nat.add (Nat.mul φ.e (Nat.mul φ.o φ.o)) (wsum L)

/-- A certificate: common factor `M` of the crossings, threshold `lam`, digits of `c + 1` bits, functions of the first kind `Lt` (squares of `∑ page values`)
and of the second kind `Ls` (squares of differences of page values). -/
structure Cert where
  m : Nat
  c : Nat
  M : Nat
  lam : Nat
  Lt : List Fn
  Ls : List Fn

namespace Cert
/-- entries of the first kind for page `q` -/
noncomputable def tT (C : Cert) (g h q : Nat) : T Nat C.m :=
  tree (fun xs => Nat.add (dot (C.Lt.map fun φ => (φ.w, φ.e, φ.XT C.m (Nat.succ C.c) h)) xs) (Nat.mul (dotc (C.Lt.map fun φ => (φ.w, Nat.mul (Nat.mul 3 φ.o) φ.e)) xs) (ones (Nat.succ C.c) C.m)))
    (C.Lt.map Fn.w) C.m (C.Lt.map fun φ => φ.lit q g)
noncomputable def tS (C : Cert) (g h q : Nat) : T Nat C.m :=
  tree (fun xs => Nat.add (dot (C.Ls.map fun φ => (φ.w, φ.e, φ.XS C.m (Nat.succ C.c) h q)) xs) (Nat.mul (dotc (C.Ls.map fun φ => (φ.w, Nat.mul (Nat.mul 4 φ.o) φ.e)) xs) (ones (Nat.succ C.c) C.m)))
    (C.Ls.map Fn.w) C.m (C.Ls.map fun φ => φ.lit q g)
noncomputable def tC (C : Cert) (g h q : Nat) : T Nat C.m := addR (fun i => rowK C.m (Nat.succ C.c) g h q i C.m) C.m 0
/-- `2 ^ c - lam - 27 ∑ e o ^ 2 - 24 ∑ e o ^ 2` -/
def shift (C : Cert) : Nat := Nat.sub (Nat.pow 2 C.c) (Nat.add C.lam (Nat.add (Nat.mul 27 (wsum C.Lt)) (Nat.mul 24 (wsum C.Ls))))
noncomputable def stat (C : Cert) (h : Nat) : Nat := Nat.add (sumY C.m (Nat.succ C.c) h C.Lt) (Nat.mul C.shift (ones (Nat.succ C.c) C.m))
def top (C : Cert) : Nat := Nat.mul (Nat.pow 2 C.c) (ones (Nat.succ C.c) C.m)
/-- the digits stay below `2 ^ (c + 1)`, with room `E` for an additional term -/
def cap (C : Cert) (E : Nat) : Bool :=
  Nat.ble (Nat.add C.lam (Nat.add (Nat.mul 27 (wsum C.Lt)) (Nat.mul 24 (wsum C.Ls)))) (Nat.pow 2 C.c) &&
    Nat.blt (Nat.add (Nat.add (Nat.mul C.M (Nat.mul C.m C.m)) (Nat.mul 12 (Nat.add (wsum C.Lt) (wsum C.Ls)))) E) (Nat.pow 2 C.c)

/-- combined entries for a page: `t` is the page whose tables of the first kind are used -/
noncomputable def leaf (C : Cert) (g h q t : Nat) : T (Nat × Nat) C.m :=
  zipR (fun k xy => (Nat.add (Nat.mul C.M k) xy, k)) C.m (C.tC g h q) (zipR (fun x y => Nat.add x y) C.m (C.tS g h q) (C.tT g h t))
where
  /-- entrywise combination of two tables -/
  zipR {α β γ : Type} (F : α → β → γ) (d : Nat) : T α d → T β d → T γ d :=
    Nat.rec (motive := fun d => T α d → T β d → T γ d) (fun a b => F a b) (fun _ ih a b => (ih a.1 b.1, ih a.2 b.2)) d

/-- plain check: all page functions in the gaps `g` and `h`; tables of the first kind do not depend on the page -/
noncomputable def check (C : Cert) (g h : Nat) : Bool :=
  all3 (fun x y z => okN C.top (Nat.add x.1 (Nat.add y.1 (Nat.add z.1 (C.stat h))))) C.m (C.leaf g h 0 0) (C.leaf g h 1 0) (C.leaf g h 2 0)
end Cert

end BookCrossing.Check
