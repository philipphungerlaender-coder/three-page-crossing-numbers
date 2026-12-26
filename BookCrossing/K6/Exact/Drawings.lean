import BookCrossing.Defs
/-! Drawings of `K_{6,n}` for `n = 4, ..., 11, 13, 14, 16, 17` with fewer crossings than the drawings for all `n`.

On the spine there are `k` vertices of the second part, three of the first, `n - k` of the second and three of the first part. The `k` vertices have the pages 000112, 001112, 001122, 011122, 011222 with the given multiplicities, the other `n - k` have the pages 221100. -/
namespace BookCrossing.K6.Exact
open BookCrossing

/-- the drawing with the pages given by `L` -/
def spine (k n : Nat) (hk : k ≤ n) (L : List (List (Fin 3))) : BookDrawing 6 n 3 where
  a i := if i.val < 3 then k + i.val else n + i.val
  b p := if p.val < k then p.val else p.val + 3
  a_inj i j h := by
    have := i.isLt; have := j.isLt
    apply Fin.ext
    by_cases c1 : i.val < 3 <;> by_cases c2 : j.val < 3 <;> simp only [c1, c2, ite_true, ite_false] at h <;> omega
  b_inj p q h := by
    apply Fin.ext
    by_cases c1 : p.val < k <;> by_cases c2 : q.val < k <;> simp only [c1, c2, ite_true, ite_false] at h <;> omega
  ab i p h := by
    have := i.isLt; have := p.isLt
    by_cases c1 : i.val < 3 <;> by_cases c2 : p.val < k <;> simp only [c1, c2, ite_true, ite_false] at h <;> omega
  page i p := (L.getD p.val []).getD i.val 0

/-- the pages of the vertices with multiplicities `x, y, z, y, x` and `d` -/
def pages (x y z d : Nat) : List (List (Fin 3)) :=
  List.replicate x [0, 0, 0, 1, 1, 2] ++ List.replicate y [0, 0, 1, 1, 1, 2] ++ List.replicate z [0, 0, 1, 1, 2, 2] ++ List.replicate y [0, 1, 1, 1, 2, 2] ++ List.replicate x [0, 1, 1, 2, 2, 2] ++
    List.replicate d [2, 2, 1, 1, 0, 0]

theorem d4 : crossings (spine 3 4 (by decide) (pages 1 0 1 1)) = 2 := by decide +kernel
theorem d5 : crossings (spine 4 5 (by decide) (pages 1 1 0 1)) = 5 := by decide +kernel
theorem d6 : crossings (spine 4 6 (by decide) (pages 1 1 0 2)) = 8 := by decide +kernel
theorem d7 : crossings (spine 5 7 (by decide) (pages 1 1 1 2)) = 14 := by decide +kernel
theorem d8 : crossings (spine 5 8 (by decide) (pages 1 1 1 3)) = 20 := by decide +kernel
theorem d9 : crossings (spine 6 9 (by decide) (pages 2 1 0 3)) = 26 := by decide +kernel
theorem d10 : crossings (spine 7 10 (by decide) (pages 2 1 1 3)) = 34 := by decide +kernel
theorem d11 : crossings (spine 7 11 (by decide) (pages 2 1 1 4)) = 43 := by decide +kernel
theorem d13 : crossings (spine 9 13 (by decide) (pages 3 1 1 4)) = 65 := by decide +kernel
theorem d14 : crossings (spine 9 14 (by decide) (pages 3 1 1 5)) = 77 := by decide +kernel
theorem d16 : crossings (spine 11 16 (by decide) (pages 3 2 1 5)) = 104 := by decide +kernel
theorem d17 : crossings (spine 11 17 (by decide) (pages 3 2 1 6)) = 119 := by decide +kernel
end BookCrossing.K6.Exact
