import BookCrossing.K8.Data1
import BookCrossing.K8.Data2
import BookCrossing.K8.Opt
import BookCrossing.Cyclic.Reverse
import BookCrossing.Cyclic.FullBound
/-!
The two certificates for `m = 8`. The functions of `Data1.lean` and `Data2.lean` are used together with their reflections, in all rotations and with all permutations of the pages.
They give lower bounds for lists of types without a good triple: `C8` contains one inequality for `n → ∞` and inequalities for the lengths 47, 44, 41, 35, 29, 23, 20, 17, 14, 11,
and `D8` contains inequalities for the lengths 44, 41, 38, 35.
-/
namespace BookCrossing.K8
open BookCrossing BookCrossing.Cyclic
/-- the tables of a function with values of `v` bits, as digits of `b` bits -/
noncomputable def w1 (v b : Nat) (t : Nat → Nat) (g : Nat) : Nat := wide3 v b 8 0 (t g)
/-- the tables of the reflected function -/
noncomputable def w2 (v b : Nat) (t : Nat → Nat) (g : Nat) : Nat := wide3 v b 8 0 (rev3 v 8 (t (Nat.mod (Nat.sub 8 g) 8)))
noncomputable def C8 : FC where
  k := 5
  c := 41
  v := 12
  M := 12613671
  mu := 1110992
  fam := [w1 12 42 fn0, w2 12 42 fn0, w1 12 42 fn1, w2 12 42 fn1, w1 12 42 fn2, w2 12 42 fn2, w1 12 42 fn3, w2 12 42 fn3, w1 12 42 fn4, w2 12 42 fn4, w1 12 42 fn5, w2 12 42 fn5, w1 12 42 fn6, w2 12 42 fn6, w1 12 42 fn7, w2 12 42 fn7]
  u := 29154
  w := 12
  qt := wide3 12 42 8 0 qs
  opt := opt
  sup := [(1, 0, 29434711), (92, 1, 28149033), (86, 1, 28046792), (80, 1, 27924983), (68, 1, 27611065), (56, 1, 27137550), (44, 1, 26345433), (38, 1, 25719953), (32, 1, 24801943), (26, 1, 23345163), (20, 1, 20794529)]
noncomputable def D8 : FC where
  k := 5
  c := 41
  v := 12
  M := 11995327
  mu := 792587
  fam := [w1 12 42 gn0, w2 12 42 gn0, w1 12 42 gn1, w2 12 42 gn1, w1 12 42 gn2, w2 12 42 gn2, w1 12 42 gn3, w2 12 42 gn3, w1 12 42 gn4, w2 12 42 gn4, w1 12 42 gn5, w2 12 42 gn5, w1 12 42 gn6, w2 12 42 gn6, w1 12 42 gn7, w2 12 42 gn7]
  u := 27909
  w := 12
  qt := wide3 12 42 8 0 rs
  opt := opt
  sup := [(86, 1, 26679980), (80, 1, 26580754), (74, 1, 26434335), (68, 1, 26252894)]
end BookCrossing.K8
