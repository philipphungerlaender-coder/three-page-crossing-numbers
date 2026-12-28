import BookCrossing.K8.Small.E31.Cert
import BookCrossing.K8.Small.E31.Live30_0
namespace BookCrossing.K8.Small.E31
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

set_option maxRecDepth 100000
theorem b30_209 : E.Bad 30 943 (58, 1, 498199390) 209 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l30_0) false false (fun h => absurd h (by decide)) k30_0 (n := 30) (N := 19) (B := 943) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v30_0 (.head _) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l30_0.P) (Q := []) trivial) hW hB
theorem b30_49 : E.Bad 30 943 (58, 1, 498199390) 49 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l30_1) false false (fun h => absurd h (by decide)) k30_1 (n := 30) (N := 1105) (B := 943) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v30_0 (.tail _ (.head _)) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l30_1.P) (Q := []) trivial) hW hB
theorem b30_152 : E.Bad 30 943 (58, 1, 498199390) 152 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l30_1) true false (fun h => absurd h (by decide)) k30_1 (n := 30) (N := 1105) (B := 943) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v30_1 (.head _) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l30_1.P) (Q := []) trivial) hW hB
end BookCrossing.K8.Small.E31
