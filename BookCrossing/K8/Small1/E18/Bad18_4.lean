import BookCrossing.K8.Small1.E18.Cert
import BookCrossing.K8.Small1.E18.Live18_0
import BookCrossing.K8.Small1.E18.Live18_1
import BookCrossing.K8.Small1.E18.Live18_2
import BookCrossing.K8.Small1.E18.Live18_3
import BookCrossing.K8.Small1.E18.Live18_4
import BookCrossing.K8.Small1.E18.Live18_5
import BookCrossing.K8.Small1.E18.Live18_6
import BookCrossing.K8.Small1.E18.Live18_7
import BookCrossing.K8.Small1.E18.Live18_8
import BookCrossing.K8.Small1.E18.Live18_9
import BookCrossing.K8.Small1.E18.Live18_10
import BookCrossing.K8.Small1.E18.Live18_11
import BookCrossing.K8.Small1.E18.Live18_12
import BookCrossing.K8.Small1.E18.Live18_13
import BookCrossing.K8.Small1.E18.Live18_14
import BookCrossing.K8.Small1.E18.Live18_15
import BookCrossing.K8.Small1.E18.Live18_16
import BookCrossing.K8.Small1.E18.Live18_17
import BookCrossing.K8.Small1.E18.Live18_18
import BookCrossing.K8.Small1.E18.Live18_19
import BookCrossing.K8.Small1.E18.Live18_20
import BookCrossing.K8.Small1.E18.Live18_21
import BookCrossing.K8.Small1.E18.Live18_22
import BookCrossing.K8.Small1.E18.Live18_23
import BookCrossing.K8.Small1.E18.Live18_24
import BookCrossing.K8.Small1.E18.Live18_25
import BookCrossing.K8.Small1.E18.Live18_26
import BookCrossing.K8.Small1.E18.Live18_27
import BookCrossing.K8.Small1.E18.Live18_28
import BookCrossing.K8.Small1.E18.Live18_29
import BookCrossing.K8.Small1.E18.Live18_30
namespace BookCrossing.K8.Small1.E18
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
theorem b18_69 : E.Bad 18 312 (34, 1, 457349237) 69 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l18_88) false false (fun h => absurd h (by decide)) k18_88 (n := 18) (N := 4879) (B := 312) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v18_149 (.head _) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l18_88.P) (Q := []) trivial) hW hB
theorem b18_220 : E.Bad 18 312 (34, 1, 457349237) 220 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l18_88) true false (fun h => absurd h (by decide)) k18_88 (n := 18) (N := 4879) (B := 312) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v18_149 (.tail _ (.head _)) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l18_88.P) (Q := []) trivial) hW hB
theorem b18_19 : E.Bad 18 312 (34, 1, 457349237) 19 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l18_89) false false (fun h => absurd h (by decide)) k18_89 (n := 18) (N := 4832) (B := 312) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v18_150 (.head _) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l18_89.P) (Q := []) trivial) hW hB
theorem b18_170 : E.Bad 18 312 (34, 1, 457349237) 170 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l18_89) true false (fun h => absurd h (by decide)) k18_89 (n := 18) (N := 4832) (B := 312) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v18_150 (.tail _ (.head _)) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l18_89.P) (Q := []) trivial) hW hB
theorem b18_312 : E.Bad 18 312 (34, 1, 457349237) 312 := DC.bad_split facts (a := ⟨1189, 3, 5, 1⟩) (by rfl) (fun p => ([[[], [], [], [], [], [375, 377, 4749], [], []], [], [[], [], [], [4135, 4136, 6322], [], [], [], []]] : List (List (List Nat))).getD p []) (by decide +kernel)
  (fun p hp hne x J hI hx hEx hD hl hW hB => match p, hp, hne, hEx with
  | 0, _, hne, hEx => DC.bad_leaf geo8 facts cap optIn refl8 (L := l18_90) false false (fun h => absurd h (by decide)) k18_90 (n := 18) (N := 4830) (B := 312) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v18_151 (.head _) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (exA_sound (Ex0 := [[], [], [], [], [], [375, 377, 4749], [], []]) (Ex := [[], [], [], [], [], [375, 377, 4749], [], []]) (S := []) (by decide +kernel) hEx (cntS_mem (S := []) trivial)) hD hl (cntP_zip (P := l18_90.P) (Q := []) trivial) hW hB
  | 1, _, hne, hEx => absurd rfl hne
  | 2, _, hne, hEx => DC.bad_leaf geo8 facts cap optIn refl8 (L := l18_91) false false (fun h => absurd h (by decide)) k18_91 (n := 18) (N := 4830) (B := 312) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v18_151 (.tail _ (.head _)) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (exA_sound (Ex0 := [[], [], [], [4135, 4136, 6322], [], [], [], []]) (Ex := [[], [], [], [4135, 4136, 6322], [], [], [], []]) (S := []) (by decide +kernel) hEx (cntS_mem (S := []) trivial)) hD hl (cntP_zip (P := l18_91.P) (Q := []) trivial) hW hB)
theorem b18_96 : E.Bad 18 312 (34, 1, 457349237) 96 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l18_92) false false (fun h => absurd h (by decide)) k18_92 (n := 18) (N := 312044) (B := 312) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v18_152 (.head _) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l18_92.P) (Q := []) trivial) hW hB
theorem b18_247 : E.Bad 18 312 (34, 1, 457349237) 247 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l18_92) true false (fun h => absurd h (by decide)) k18_92 (n := 18) (N := 312044) (B := 312) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v18_152 (.tail _ (.head _)) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l18_92.P) (Q := []) trivial) hW hB
theorem b18_95 : E.Bad 18 312 (34, 1, 457349237) 95 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l18_93) false false (fun h => absurd h (by decide)) k18_93 (n := 18) (N := 311642) (B := 312) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v18_153 (.head _) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l18_93.P) (Q := []) trivial) hW hB
theorem b18_246 : E.Bad 18 312 (34, 1, 457349237) 246 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l18_93) true false (fun h => absurd h (by decide)) k18_93 (n := 18) (N := 311642) (B := 312) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v18_153 (.tail _ (.head _)) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l18_93.P) (Q := []) trivial) hW hB
theorem b18_117 : E.Bad 18 312 (34, 1, 457349237) 117 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l18_94) false false (fun h => absurd h (by decide)) k18_94 (n := 18) (N := 312896) (B := 312) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v18_154 (.head _) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l18_94.P) (Q := []) trivial) hW hB
theorem b18_268 : E.Bad 18 312 (34, 1, 457349237) 268 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l18_94) true false (fun h => absurd h (by decide)) k18_94 (n := 18) (N := 312896) (B := 312) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v18_154 (.tail _ (.head _)) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l18_94.P) (Q := []) trivial) hW hB
theorem b18_5 : E.Bad 18 312 (34, 1, 457349237) 5 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l18_95) false false (fun h => absurd h (by decide)) k18_95 (n := 18) (N := 4855) (B := 312) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v18_155 (.head _) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l18_95.P) (Q := []) trivial) hW hB
theorem b18_156 : E.Bad 18 312 (34, 1, 457349237) 156 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l18_95) true false (fun h => absurd h (by decide)) k18_95 (n := 18) (N := 4855) (B := 312) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v18_155 (.tail _ (.head _)) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l18_95.P) (Q := []) trivial) hW hB
theorem b18_64 : E.Bad 18 312 (34, 1, 457349237) 64 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l18_96) false false (fun h => absurd h (by decide)) k18_96 (n := 18) (N := 312168) (B := 312) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v18_156 (.head _) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l18_96.P) (Q := []) trivial) hW hB
theorem b18_215 : E.Bad 18 312 (34, 1, 457349237) 215 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l18_96) true false (fun h => absurd h (by decide)) k18_96 (n := 18) (N := 312168) (B := 312) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v18_156 (.tail _ (.head _)) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l18_96.P) (Q := []) trivial) hW hB
theorem b18_91 : E.Bad 18 312 (34, 1, 457349237) 91 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l18_97) false false (fun h => absurd h (by decide)) k18_97 (n := 18) (N := 311017) (B := 312) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v18_157 (.head _) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l18_97.P) (Q := []) trivial) hW hB
theorem b18_242 : E.Bad 18 312 (34, 1, 457349237) 242 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l18_97) true false (fun h => absurd h (by decide)) k18_97 (n := 18) (N := 311017) (B := 312) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v18_157 (.tail _ (.head _)) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l18_97.P) (Q := []) trivial) hW hB
theorem b18_94 : E.Bad 18 312 (34, 1, 457349237) 94 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l18_98) false false (fun h => absurd h (by decide)) k18_98 (n := 18) (N := 4863) (B := 312) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v18_158 (.head _) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l18_98.P) (Q := []) trivial) hW hB
theorem b18_245 : E.Bad 18 312 (34, 1, 457349237) 245 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l18_98) true false (fun h => absurd h (by decide)) k18_98 (n := 18) (N := 4863) (B := 312) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v18_158 (.tail _ (.head _)) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l18_98.P) (Q := []) trivial) hW hB
theorem b18_71 : E.Bad 18 312 (34, 1, 457349237) 71 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l18_99) false false (fun h => absurd h (by decide)) k18_99 (n := 18) (N := 4809) (B := 312) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v18_159 (.head _) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l18_99.P) (Q := []) trivial) hW hB
theorem b18_222 : E.Bad 18 312 (34, 1, 457349237) 222 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l18_99) true false (fun h => absurd h (by decide)) k18_99 (n := 18) (N := 4809) (B := 312) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v18_159 (.tail _ (.head _)) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l18_99.P) (Q := []) trivial) hW hB
theorem b18_129 : E.Bad 18 312 (34, 1, 457349237) 129 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l18_100) false false (fun h => absurd h (by decide)) k18_100 (n := 18) (N := 311489) (B := 312) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v18_160 (.head _) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l18_100.P) (Q := []) trivial) hW hB
theorem b18_280 : E.Bad 18 312 (34, 1, 457349237) 280 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l18_100) true false (fun h => absurd h (by decide)) k18_100 (n := 18) (N := 311489) (B := 312) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v18_160 (.tail _ (.head _)) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l18_100.P) (Q := []) trivial) hW hB
theorem b18_136 : E.Bad 18 312 (34, 1, 457349237) 136 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l18_101) false true (fun _ => rfl) k18_101 (n := 18) (N := 1) (B := 312) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v18_161 (.head _) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l18_101.P) (Q := []) trivial) hW hB
theorem b18_287 : E.Bad 18 312 (34, 1, 457349237) 287 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l18_101) true true (fun _ => rfl) k18_101 (n := 18) (N := 1) (B := 312) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v18_161 (.tail _ (.head _)) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l18_101.P) (Q := []) trivial) hW hB
theorem b18_99 : E.Bad 18 312 (34, 1, 457349237) 99 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l18_102) false false (fun h => absurd h (by decide)) k18_102 (n := 18) (N := 310314) (B := 312) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v18_162 (.head _) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l18_102.P) (Q := []) trivial) hW hB
theorem b18_250 : E.Bad 18 312 (34, 1, 457349237) 250 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l18_102) true false (fun h => absurd h (by decide)) k18_102 (n := 18) (N := 310314) (B := 312) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v18_162 (.tail _ (.head _)) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l18_102.P) (Q := []) trivial) hW hB
theorem b18_142 : E.Bad 18 312 (34, 1, 457349237) 142 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l18_103) false false (fun h => absurd h (by decide)) k18_103 (n := 18) (N := 4881) (B := 312) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v18_163 (.head _) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l18_103.P) (Q := []) trivial) hW hB
theorem b18_293 : E.Bad 18 312 (34, 1, 457349237) 293 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l18_103) true false (fun h => absurd h (by decide)) k18_103 (n := 18) (N := 4881) (B := 312) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v18_163 (.tail _ (.head _)) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l18_103.P) (Q := []) trivial) hW hB
theorem b18_149 : E.Bad 18 312 (34, 1, 457349237) 149 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l18_104) false false (fun h => absurd h (by decide)) k18_104 (n := 18) (N := 304348) (B := 312) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v18_164 (.head _) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l18_104.P) (Q := []) trivial) hW hB
theorem b18_300 : E.Bad 18 312 (34, 1, 457349237) 300 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l18_104) true false (fun h => absurd h (by decide)) k18_104 (n := 18) (N := 304348) (B := 312) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v18_164 (.tail _ (.head _)) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l18_104.P) (Q := []) trivial) hW hB
theorem b18_304 : E.Bad 18 312 (34, 1, 457349237) 304 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l18_105) false false (fun h => absurd h (by decide)) k18_105 (n := 18) (N := 4849) (B := 312) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v18_165 (.head _) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l18_105.P) (Q := []) trivial) hW hB
theorem b18_102 : E.Bad 18 312 (34, 1, 457349237) 102 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l18_106) false false (fun h => absurd h (by decide)) k18_106 (n := 18) (N := 4867) (B := 312) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v18_165 (.tail _ (.head _)) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l18_106.P) (Q := []) trivial) hW hB
theorem b18_253 : E.Bad 18 312 (34, 1, 457349237) 253 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l18_106) true false (fun h => absurd h (by decide)) k18_106 (n := 18) (N := 4867) (B := 312) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v18_166 (.head _) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l18_106.P) (Q := []) trivial) hW hB
theorem b18_92 : E.Bad 18 312 (34, 1, 457349237) 92 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l18_107) false false (fun h => absurd h (by decide)) k18_107 (n := 18) (N := 313157) (B := 312) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v18_166 (.tail _ (.head _)) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l18_107.P) (Q := []) trivial) hW hB
theorem b18_243 : E.Bad 18 312 (34, 1, 457349237) 243 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l18_107) true false (fun h => absurd h (by decide)) k18_107 (n := 18) (N := 313157) (B := 312) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v18_167 (.head _) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l18_107.P) (Q := []) trivial) hW hB
theorem b18_138 : E.Bad 18 312 (34, 1, 457349237) 138 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l18_108) false false (fun h => absurd h (by decide)) k18_108 (n := 18) (N := 311566) (B := 312) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v18_167 (.tail _ (.head _)) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l18_108.P) (Q := []) trivial) hW hB
theorem b18_289 : E.Bad 18 312 (34, 1, 457349237) 289 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l18_108) true false (fun h => absurd h (by decide)) k18_108 (n := 18) (N := 311566) (B := 312) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v18_168 (.head _) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l18_108.P) (Q := []) trivial) hW hB
theorem b18_48 : E.Bad 18 312 (34, 1, 457349237) 48 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l18_109) false false (fun h => absurd h (by decide)) k18_109 (n := 18) (N := 313154) (B := 312) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v18_168 (.tail _ (.head _)) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l18_109.P) (Q := []) trivial) hW hB
theorem b18_199 : E.Bad 18 312 (34, 1, 457349237) 199 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l18_109) true false (fun h => absurd h (by decide)) k18_109 (n := 18) (N := 313154) (B := 312) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v18_169 (.head _) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l18_109.P) (Q := []) trivial) hW hB
end BookCrossing.K8.Small1.E18
