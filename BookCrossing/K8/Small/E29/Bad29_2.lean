import BookCrossing.K8.Small.E29.Cert
import BookCrossing.K8.Small.E29.Live29_0
import BookCrossing.K8.Small.E29.Live29_1
import BookCrossing.K8.Small.E29.Live29_2
import BookCrossing.K8.Small.E29.Live29_3
import BookCrossing.K8.Small.E29.Live29_4
import BookCrossing.K8.Small.E29.Live29_5
import BookCrossing.K8.Small.E29.Live29_6
import BookCrossing.K8.Small.E29.Live29_7
import BookCrossing.K8.Small.E29.Live29_8
import BookCrossing.K8.Small.E29.Live29_9
import BookCrossing.K8.Small.E29.Live29_10
import BookCrossing.K8.Small.E29.Live29_11
import BookCrossing.K8.Small.E29.Live29_12
import BookCrossing.K8.Small.E29.Live29_13
import BookCrossing.K8.Small.E29.Live29_14
import BookCrossing.K8.Small.E29.Live29_15
import BookCrossing.K8.Small.E29.Live29_16
import BookCrossing.K8.Small.E29.Live29_17
import BookCrossing.K8.Small.E29.Live29_18
import BookCrossing.K8.Small.E29.Live29_19
import BookCrossing.K8.Small.E29.Live29_20
import BookCrossing.K8.Small.E29.Live29_21
import BookCrossing.K8.Small.E29.Live29_22
import BookCrossing.K8.Small.E29.Live29_23
import BookCrossing.K8.Small.E29.Live29_24
import BookCrossing.K8.Small.E29.Live29_25
import BookCrossing.K8.Small.E29.Live29_26
import BookCrossing.K8.Small.E29.Live29_27
import BookCrossing.K8.Small.E29.Live29_28
import BookCrossing.K8.Small.E29.Live29_29
namespace BookCrossing.K8.Small.E29
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

set_option maxRecDepth 100000
theorem b29_213 : E.Bad 29 879 (56, 1, 506042990) 213 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l29_116) false false (fun h => absurd h (by decide)) k29_116 (n := 29) (N := 4560) (B := 879) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v29_171 (.tail _ (.head _)) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l29_116.P) (Q := []) trivial) hW hB
theorem b29_44 : E.Bad 29 879 (56, 1, 506042990) 44 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l29_117) false true (fun _ => rfl) k29_117 (n := 29) (N := 1) (B := 879) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v29_172 (.head _) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l29_117.P) (Q := []) trivial) hW hB
theorem b29_147 : E.Bad 29 879 (56, 1, 506042990) 147 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l29_117) true true (fun _ => rfl) k29_117 (n := 29) (N := 1) (B := 879) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v29_172 (.tail _ (.head _)) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l29_117.P) (Q := []) trivial) hW hB
theorem b29_16 : E.Bad 29 879 (56, 1, 506042990) 16 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l29_118) false false (fun h => absurd h (by decide)) k29_118 (n := 29) (N := 290044) (B := 879) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v29_173 (.head _) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l29_118.P) (Q := []) trivial) hW hB
theorem b29_119 : E.Bad 29 879 (56, 1, 506042990) 119 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l29_118) true false (fun h => absurd h (by decide)) k29_118 (n := 29) (N := 290044) (B := 879) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v29_173 (.tail _ (.head _)) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l29_118.P) (Q := []) trivial) hW hB
theorem b29_97 : E.Bad 29 879 (56, 1, 506042990) 97 := fun x J hI hx _ hD hl hW hB =>
  (cnt_split (sD 4) 10 18 x J hl (by decide)).elim
    (fun h0 => DC.bad_leaf geo8 facts cap optIn refl8 (L := l29_119) false true (fun _ => rfl) k29_119 (n := 29) (N := 1) (B := 879) (by decide +kernel) rfl (Q := [(cpl (sD 4))]) rfl (by decide +kernel) v29_174 (.head _) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l29_119.P) (Q := [(cpl (sD 4))]) ⟨h0, trivial⟩) hW hB)
    (fun h0 => DC.bad_leaf geo8 facts cap optIn refl8 (L := l29_120) false true (fun _ => rfl) k29_120 (n := 29) (N := 1) (B := 879) (by decide +kernel) rfl (Q := [(sD 4)]) rfl (by decide +kernel) v29_175 (.head _) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l29_120.P) (Q := [(sD 4)]) ⟨h0, trivial⟩) hW hB)
theorem b29_200 : E.Bad 29 879 (56, 1, 506042990) 200 := fun x J hI hx _ hD hl hW hB =>
  (cnt_split (sD 4) 10 18 x J hl (by decide)).elim
    (fun h0 => DC.bad_leaf geo8 facts cap optIn refl8 (L := l29_119) true true (fun _ => rfl) k29_119 (n := 29) (N := 1) (B := 879) (by decide +kernel) rfl (Q := [(cpl (sD 4))]) rfl (by decide +kernel) v29_174 (.tail _ (.head _)) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l29_119.P) (Q := [(cpl (sD 4))]) ⟨h0, trivial⟩) hW hB)
    (fun h0 => DC.bad_leaf geo8 facts cap optIn refl8 (L := l29_120) true true (fun _ => rfl) k29_120 (n := 29) (N := 1) (B := 879) (by decide +kernel) rfl (Q := [(sD 4)]) rfl (by decide +kernel) v29_175 (.tail _ (.head _)) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l29_120.P) (Q := [(sD 4)]) ⟨h0, trivial⟩) hW hB)
theorem b29_43 : E.Bad 29 879 (56, 1, 506042990) 43 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l29_121) false false (fun h => absurd h (by decide)) k29_121 (n := 29) (N := 4610) (B := 879) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v29_176 (.head _) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l29_121.P) (Q := []) trivial) hW hB
theorem b29_146 : E.Bad 29 879 (56, 1, 506042990) 146 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l29_121) true false (fun h => absurd h (by decide)) k29_121 (n := 29) (N := 4610) (B := 879) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v29_176 (.tail _ (.head _)) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l29_121.P) (Q := []) trivial) hW hB
theorem b29_60 : E.Bad 29 879 (56, 1, 506042990) 60 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l29_122) false false (fun h => absurd h (by decide)) k29_122 (n := 29) (N := 4623) (B := 879) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v29_177 (.head _) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l29_122.P) (Q := []) trivial) hW hB
theorem b29_163 : E.Bad 29 879 (56, 1, 506042990) 163 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l29_122) true false (fun h => absurd h (by decide)) k29_122 (n := 29) (N := 4623) (B := 879) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v29_177 (.tail _ (.head _)) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l29_122.P) (Q := []) trivial) hW hB
theorem b29_81 : E.Bad 29 879 (56, 1, 506042990) 81 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l29_123) false false (fun h => absurd h (by decide)) k29_123 (n := 29) (N := 4598) (B := 879) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v29_178 (.head _) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l29_123.P) (Q := []) trivial) hW hB
theorem b29_184 : E.Bad 29 879 (56, 1, 506042990) 184 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l29_123) true false (fun h => absurd h (by decide)) k29_123 (n := 29) (N := 4598) (B := 879) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v29_178 (.tail _ (.head _)) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l29_123.P) (Q := []) trivial) hW hB
theorem b29_4 : E.Bad 29 879 (56, 1, 506042990) 4 := fun x J hI hx _ hD hl hW hB =>
  (cnt_split (sD 2) 10 18 x J hl (by decide)).elim
    (fun h0 => DC.bad_leaf geo8 facts cap optIn refl8 (L := l29_124) false false (fun h => absurd h (by decide)) k29_124 (n := 29) (N := 296250) (B := 879) (by decide +kernel) rfl (Q := [(cpl (sD 2))]) rfl (by decide +kernel) v29_179 (.head _) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l29_124.P) (Q := [(cpl (sD 2))]) ⟨h0, trivial⟩) hW hB)
    (fun h0 => DC.bad_leaf geo8 facts cap optIn refl8 (L := l29_125) false false (fun h => absurd h (by decide)) k29_125 (n := 29) (N := 296250) (B := 879) (by decide +kernel) rfl (Q := [(sD 2)]) rfl (by decide +kernel) v29_180 (.head _) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l29_125.P) (Q := [(sD 2)]) ⟨h0, trivial⟩) hW hB)
theorem b29_107 : E.Bad 29 879 (56, 1, 506042990) 107 := fun x J hI hx _ hD hl hW hB =>
  (cnt_split (sD 6) 10 18 x J hl (by decide)).elim
    (fun h0 => DC.bad_leaf geo8 facts cap optIn refl8 (L := l29_124) true false (fun h => absurd h (by decide)) k29_124 (n := 29) (N := 296250) (B := 879) (by decide +kernel) rfl (Q := [(cpl (sD 6))]) rfl (by decide +kernel) v29_179 (.tail _ (.head _)) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l29_124.P) (Q := [(cpl (sD 6))]) ⟨h0, trivial⟩) hW hB)
    (fun h0 => DC.bad_leaf geo8 facts cap optIn refl8 (L := l29_125) true false (fun h => absurd h (by decide)) k29_125 (n := 29) (N := 296250) (B := 879) (by decide +kernel) rfl (Q := [(sD 6)]) rfl (by decide +kernel) v29_180 (.tail _ (.head _)) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l29_125.P) (Q := [(sD 6)]) ⟨h0, trivial⟩) hW hB)
theorem b29_215 : E.Bad 29 879 (56, 1, 506042990) 215 := DC.bad_split facts (a := ⟨1189, 3, 5, 1⟩) (by rfl) (fun p => ([[[], [], [], [], [], [375, 377, 4749], [], []], [], [[], [], [], [4135, 4136, 6322], [], [], [], []]] : List (List (List Nat))).getD p []) (by decide +kernel)
  (fun p hp hne x J hI hx hEx hD hl hW hB => match p, hp, hne, hEx with
  | 0, _, hne, hEx => DC.bad_leaf geo8 facts cap optIn refl8 (L := l29_126) false false (fun h => absurd h (by decide)) k29_126 (n := 29) (N := 4437) (B := 879) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v29_181 (.head _) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (exA_sound (Ex0 := [[], [], [], [], [], [375, 377, 4749], [], []]) (Ex := [[], [], [], [], [], [375, 377, 4749], [], []]) (S := []) (by decide +kernel) hEx (cntS_mem (S := []) trivial)) hD hl (cntP_zip (P := l29_126.P) (Q := []) trivial) hW hB
  | 1, _, hne, hEx => absurd rfl hne
  | 2, _, hne, hEx => DC.bad_leaf geo8 facts cap optIn refl8 (L := l29_127) false false (fun h => absurd h (by decide)) k29_127 (n := 29) (N := 4437) (B := 879) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v29_181 (.tail _ (.head _)) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (exA_sound (Ex0 := [[], [], [], [4135, 4136, 6322], [], [], [], []]) (Ex := [[], [], [], [4135, 4136, 6322], [], [], [], []]) (S := []) (by decide +kernel) hEx (cntS_mem (S := []) trivial)) hD hl (cntP_zip (P := l29_127.P) (Q := []) trivial) hW hB)
theorem b29_15 : E.Bad 29 879 (56, 1, 506042990) 15 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l29_128) false false (fun h => absurd h (by decide)) k29_128 (n := 29) (N := 293454) (B := 879) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v29_182 (.head _) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l29_128.P) (Q := []) trivial) hW hB
theorem b29_118 : E.Bad 29 879 (56, 1, 506042990) 118 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l29_128) true false (fun h => absurd h (by decide)) k29_128 (n := 29) (N := 293454) (B := 879) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v29_182 (.tail _ (.head _)) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l29_128.P) (Q := []) trivial) hW hB
theorem b29_95 : E.Bad 29 879 (56, 1, 506042990) 95 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l29_129) false true (fun _ => rfl) k29_129 (n := 29) (N := 1) (B := 879) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v29_183 (.head _) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l29_129.P) (Q := []) trivial) hW hB
theorem b29_198 : E.Bad 29 879 (56, 1, 506042990) 198 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l29_129) true true (fun _ => rfl) k29_129 (n := 29) (N := 1) (B := 879) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v29_183 (.tail _ (.head _)) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l29_129.P) (Q := []) trivial) hW hB
theorem b29_73 : E.Bad 29 879 (56, 1, 506042990) 73 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l29_130) false false (fun h => absurd h (by decide)) k29_130 (n := 29) (N := 4560) (B := 879) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v29_184 (.head _) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l29_130.P) (Q := []) trivial) hW hB
theorem b29_176 : E.Bad 29 879 (56, 1, 506042990) 176 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l29_130) true false (fun h => absurd h (by decide)) k29_130 (n := 29) (N := 4560) (B := 879) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v29_184 (.tail _ (.head _)) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l29_130.P) (Q := []) trivial) hW hB
theorem b29_68 : E.Bad 29 879 (56, 1, 506042990) 68 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l29_131) false false (fun h => absurd h (by decide)) k29_131 (n := 29) (N := 4521) (B := 879) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v29_185 (.head _) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l29_131.P) (Q := []) trivial) hW hB
theorem b29_171 : E.Bad 29 879 (56, 1, 506042990) 171 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l29_131) true false (fun h => absurd h (by decide)) k29_131 (n := 29) (N := 4521) (B := 879) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v29_185 (.tail _ (.head _)) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l29_131.P) (Q := []) trivial) hW hB
theorem b29_90 : E.Bad 29 879 (56, 1, 506042990) 90 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l29_132) false true (fun _ => rfl) k29_132 (n := 29) (N := 1) (B := 879) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v29_186 (.head _) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l29_132.P) (Q := []) trivial) hW hB
theorem b29_193 : E.Bad 29 879 (56, 1, 506042990) 193 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l29_132) true true (fun _ => rfl) k29_132 (n := 29) (N := 1) (B := 879) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v29_186 (.tail _ (.head _)) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l29_132.P) (Q := []) trivial) hW hB
theorem b29_23 : E.Bad 29 879 (56, 1, 506042990) 23 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l29_133) false false (fun h => absurd h (by decide)) k29_133 (n := 29) (N := 295892) (B := 879) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v29_187 (.head _) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l29_133.P) (Q := []) trivial) hW hB
theorem b29_126 : E.Bad 29 879 (56, 1, 506042990) 126 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l29_133) true false (fun h => absurd h (by decide)) k29_133 (n := 29) (N := 295892) (B := 879) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v29_187 (.tail _ (.head _)) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l29_133.P) (Q := []) trivial) hW hB
theorem b29_1 : E.Bad 29 879 (56, 1, 506042990) 1 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l29_134) false false (fun h => absurd h (by decide)) k29_134 (n := 29) (N := 296002) (B := 879) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v29_188 (.head _) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l29_134.P) (Q := []) trivial) hW hB
theorem b29_104 : E.Bad 29 879 (56, 1, 506042990) 104 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l29_134) true false (fun h => absurd h (by decide)) k29_134 (n := 29) (N := 296002) (B := 879) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v29_188 (.tail _ (.head _)) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l29_134.P) (Q := []) trivial) hW hB
theorem b29_207 : E.Bad 29 879 (56, 1, 506042990) 207 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l29_135) false false (fun h => absurd h (by decide)) k29_135 (n := 29) (N := 4593) (B := 879) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v29_189 (.head _) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l29_135.P) (Q := []) trivial) hW hB
theorem b29_86 : E.Bad 29 879 (56, 1, 506042990) 86 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l29_136) false true (fun _ => rfl) k29_136 (n := 29) (N := 1) (B := 879) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v29_189 (.tail _ (.head _)) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l29_136.P) (Q := []) trivial) hW hB
theorem b29_189 : E.Bad 29 879 (56, 1, 506042990) 189 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l29_136) true true (fun _ => rfl) k29_136 (n := 29) (N := 1) (B := 879) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v29_190 (.head _) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l29_136.P) (Q := []) trivial) hW hB
theorem b29_47 : E.Bad 29 879 (56, 1, 506042990) 47 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l29_137) false true (fun _ => rfl) k29_137 (n := 29) (N := 1) (B := 879) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v29_190 (.tail _ (.head _)) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l29_137.P) (Q := []) trivial) hW hB
theorem b29_150 : E.Bad 29 879 (56, 1, 506042990) 150 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l29_137) true true (fun _ => rfl) k29_137 (n := 29) (N := 1) (B := 879) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v29_191 (.head _) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l29_137.P) (Q := []) trivial) hW hB
theorem b29_208 : E.Bad 29 879 (56, 1, 506042990) 208 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l29_138) false false (fun h => absurd h (by decide)) k29_138 (n := 29) (N := 4352) (B := 879) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v29_191 (.tail _ (.head _)) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l29_138.P) (Q := []) trivial) hW hB
theorem b29_82 : E.Bad 29 879 (56, 1, 506042990) 82 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l29_139) false false (fun h => absurd h (by decide)) k29_139 (n := 29) (N := 4620) (B := 879) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v29_192 (.head _) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l29_139.P) (Q := []) trivial) hW hB
theorem b29_185 : E.Bad 29 879 (56, 1, 506042990) 185 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l29_139) true false (fun h => absurd h (by decide)) k29_139 (n := 29) (N := 4620) (B := 879) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v29_192 (.tail _ (.head _)) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l29_139.P) (Q := []) trivial) hW hB
theorem b29_21 : E.Bad 29 879 (56, 1, 506042990) 21 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l29_140) false false (fun h => absurd h (by decide)) k29_140 (n := 29) (N := 4615) (B := 879) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v29_193 (.head _) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l29_140.P) (Q := []) trivial) hW hB
theorem b29_124 : E.Bad 29 879 (56, 1, 506042990) 124 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l29_140) true false (fun h => absurd h (by decide)) k29_140 (n := 29) (N := 4615) (B := 879) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v29_193 (.tail _ (.head _)) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l29_140.P) (Q := []) trivial) hW hB
end BookCrossing.K8.Small.E29
