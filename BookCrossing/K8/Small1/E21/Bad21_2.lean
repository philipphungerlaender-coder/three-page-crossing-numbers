import BookCrossing.K8.Small1.E21.Cert
import BookCrossing.K8.Small1.E21.Live21_0
import BookCrossing.K8.Small1.E21.Live21_1
import BookCrossing.K8.Small1.E21.Live21_2
import BookCrossing.K8.Small1.E21.Live21_3
import BookCrossing.K8.Small1.E21.Live21_4
import BookCrossing.K8.Small1.E21.Live21_5
import BookCrossing.K8.Small1.E21.Live21_6
import BookCrossing.K8.Small1.E21.Live21_7
import BookCrossing.K8.Small1.E21.Live21_8
import BookCrossing.K8.Small1.E21.Live21_9
import BookCrossing.K8.Small1.E21.Live21_10
import BookCrossing.K8.Small1.E21.Live21_11
import BookCrossing.K8.Small1.E21.Live21_12
import BookCrossing.K8.Small1.E21.Live21_13
import BookCrossing.K8.Small1.E21.Live21_14
import BookCrossing.K8.Small1.E21.Live21_15
import BookCrossing.K8.Small1.E21.Live21_16
import BookCrossing.K8.Small1.E21.Live21_17
import BookCrossing.K8.Small1.E21.Live21_18
import BookCrossing.K8.Small1.E21.Live21_19
import BookCrossing.K8.Small1.E21.Live21_20
import BookCrossing.K8.Small1.E21.Live21_21
import BookCrossing.K8.Small1.E21.Live21_22
import BookCrossing.K8.Small1.E21.Live21_23
namespace BookCrossing.K8.Small1.E21
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
theorem b21_309 : E.Bad 21 438 (40, 1, 470149659) 309 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l21_45) false false (fun h => absurd h (by decide)) k21_45 (n := 21) (N := 3499) (B := 438) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v21_75 (.head _) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l21_45.P) (Q := []) trivial) hW hB
theorem b21_123 : E.Bad 21 438 (40, 1, 470149659) 123 := DC.bad_split facts (a := ⟨997, 3, 0, 1⟩) (by rfl) (fun p => ([[[], [], [], [], [], [1811, 6183, 6185], [], []], [], [[], [], [], [238, 2424, 2425], [], [], [], []]] : List (List (List Nat))).getD p []) (by decide +kernel)
  (fun p hp hne x J hI hx hEx hD hl hW hB => match p, hp, hne, hEx with
  | 0, _, hne, hEx => DC.bad_leaf geo8 facts cap optIn refl8 (L := l21_46) false false (fun h => absurd h (by decide)) k21_46 (n := 21) (N := 3489) (B := 438) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v21_75 (.tail _ (.head _)) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (exA_sound (Ex0 := [[], [], [], [], [], [1811, 6183, 6185], [], []]) (Ex := [[], [], [], [], [], [1811, 6183, 6185], [], []]) (S := []) (by decide +kernel) hEx (cntS_mem (S := []) trivial)) hD hl (cntP_zip (P := l21_46.P) (Q := []) trivial) hW hB
  | 1, _, hne, hEx => absurd rfl hne
  | 2, _, hne, hEx => DC.bad_leaf geo8 facts cap optIn refl8 (L := l21_47) false false (fun h => absurd h (by decide)) k21_47 (n := 21) (N := 3489) (B := 438) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v21_76 (.tail _ (.head _)) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (exA_sound (Ex0 := [[], [], [], [238, 2424, 2425], [], [], [], []]) (Ex := [[], [], [], [238, 2424, 2425], [], [], [], []]) (S := []) (by decide +kernel) hEx (cntS_mem (S := []) trivial)) hD hl (cntP_zip (P := l21_47.P) (Q := []) trivial) hW hB)
theorem b21_274 : E.Bad 21 438 (40, 1, 470149659) 274 := DC.bad_split facts (a := ⟨4143, 3, 2, 1⟩) (by rfl) (fun p => ([[[], [], [], [], [], [3618, 1432, 3619], [], []], [], [[], [], [], [4497, 125, 4499], [], [], [], []]] : List (List (List Nat))).getD p []) (by decide +kernel)
  (fun p hp hne x J hI hx hEx hD hl hW hB => match p, hp, hne, hEx with
  | 0, _, hne, hEx => DC.bad_leaf geo8 facts cap optIn refl8 (L := l21_47) true false (fun h => absurd h (by decide)) k21_47 (n := 21) (N := 3489) (B := 438) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v21_77 (.head _) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (exA_sound (Ex0 := [[], [], [], [], [], [3618, 1432, 3619], [], []]) (Ex := [[], [], [], [], [], [3618, 1432, 3619], [], []]) (S := []) (by decide +kernel) hEx (cntS_mem (S := []) trivial)) hD hl (cntP_zip (P := l21_47.P) (Q := []) trivial) hW hB
  | 1, _, hne, hEx => absurd rfl hne
  | 2, _, hne, hEx => DC.bad_leaf geo8 facts cap optIn refl8 (L := l21_46) true false (fun h => absurd h (by decide)) k21_46 (n := 21) (N := 3489) (B := 438) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v21_76 (.head _) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (exA_sound (Ex0 := [[], [], [], [4497, 125, 4499], [], [], [], []]) (Ex := [[], [], [], [4497, 125, 4499], [], [], [], []]) (S := []) (by decide +kernel) hEx (cntS_mem (S := []) trivial)) hD hl (cntP_zip (P := l21_46.P) (Q := []) trivial) hW hB)
theorem b21_127 : E.Bad 21 438 (40, 1, 470149659) 127 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l21_48) false false (fun h => absurd h (by decide)) k21_48 (n := 21) (N := 224293) (B := 438) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v21_77 (.tail _ (.head _)) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l21_48.P) (Q := []) trivial) hW hB
theorem b21_278 : E.Bad 21 438 (40, 1, 470149659) 278 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l21_48) true false (fun h => absurd h (by decide)) k21_48 (n := 21) (N := 224293) (B := 438) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v21_78 (.head _) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l21_48.P) (Q := []) trivial) hW hB
theorem b21_14 : E.Bad 21 438 (40, 1, 470149659) 14 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l21_49) false false (fun h => absurd h (by decide)) k21_49 (n := 21) (N := 219979) (B := 438) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v21_78 (.tail _ (.head _)) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l21_49.P) (Q := []) trivial) hW hB
theorem b21_165 : E.Bad 21 438 (40, 1, 470149659) 165 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l21_49) true false (fun h => absurd h (by decide)) k21_49 (n := 21) (N := 219979) (B := 438) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v21_79 (.head _) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l21_49.P) (Q := []) trivial) hW hB
theorem b21_58 : E.Bad 21 438 (40, 1, 470149659) 58 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l21_50) false false (fun h => absurd h (by decide)) k21_50 (n := 21) (N := 3477) (B := 438) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v21_79 (.tail _ (.head _)) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l21_50.P) (Q := []) trivial) hW hB
theorem b21_209 : E.Bad 21 438 (40, 1, 470149659) 209 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l21_50) true false (fun h => absurd h (by decide)) k21_50 (n := 21) (N := 3477) (B := 438) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v21_80 (.head _) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l21_50.P) (Q := []) trivial) hW hB
theorem b21_59 : E.Bad 21 438 (40, 1, 470149659) 59 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l21_51) false true (fun _ => rfl) k21_51 (n := 21) (N := 1) (B := 438) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v21_80 (.tail _ (.head _)) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l21_51.P) (Q := []) trivial) hW hB
theorem b21_210 : E.Bad 21 438 (40, 1, 470149659) 210 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l21_51) true true (fun _ => rfl) k21_51 (n := 21) (N := 1) (B := 438) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v21_81 (.head _) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l21_51.P) (Q := []) trivial) hW hB
theorem b21_97 : E.Bad 21 438 (40, 1, 470149659) 97 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l21_52) false false (fun h => absurd h (by decide)) k21_52 (n := 21) (N := 224255) (B := 438) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v21_81 (.tail _ (.head _)) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l21_52.P) (Q := []) trivial) hW hB
theorem b21_248 : E.Bad 21 438 (40, 1, 470149659) 248 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l21_52) true false (fun h => absurd h (by decide)) k21_52 (n := 21) (N := 224255) (B := 438) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v21_82 (.head _) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l21_52.P) (Q := []) trivial) hW hB
theorem b21_3 : E.Bad 21 438 (40, 1, 470149659) 3 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l21_53) false true (fun _ => rfl) k21_53 (n := 21) (N := 1) (B := 438) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v21_82 (.tail _ (.head _)) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l21_53.P) (Q := []) trivial) hW hB
theorem b21_154 : E.Bad 21 438 (40, 1, 470149659) 154 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l21_53) true true (fun _ => rfl) k21_53 (n := 21) (N := 1) (B := 438) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v21_83 (.head _) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l21_53.P) (Q := []) trivial) hW hB
theorem b21_137 : E.Bad 21 438 (40, 1, 470149659) 137 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l21_54) false false (fun h => absurd h (by decide)) k21_54 (n := 21) (N := 224887) (B := 438) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v21_83 (.tail _ (.head _)) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l21_54.P) (Q := []) trivial) hW hB
theorem b21_288 : E.Bad 21 438 (40, 1, 470149659) 288 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l21_54) true false (fun h => absurd h (by decide)) k21_54 (n := 21) (N := 224887) (B := 438) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v21_84 (.head _) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l21_54.P) (Q := []) trivial) hW hB
theorem b21_28 : E.Bad 21 438 (40, 1, 470149659) 28 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l21_55) false true (fun _ => rfl) k21_55 (n := 21) (N := 1) (B := 438) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v21_84 (.tail _ (.head _)) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l21_55.P) (Q := []) trivial) hW hB
theorem b21_179 : E.Bad 21 438 (40, 1, 470149659) 179 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l21_55) true true (fun _ => rfl) k21_55 (n := 21) (N := 1) (B := 438) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v21_85 (.head _) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l21_55.P) (Q := []) trivial) hW hB
theorem b21_18 : E.Bad 21 438 (40, 1, 470149659) 18 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l21_56) false true (fun _ => rfl) k21_56 (n := 21) (N := 1) (B := 438) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v21_85 (.tail _ (.head _)) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l21_56.P) (Q := []) trivial) hW hB
theorem b21_169 : E.Bad 21 438 (40, 1, 470149659) 169 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l21_56) true true (fun _ => rfl) k21_56 (n := 21) (N := 1) (B := 438) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v21_86 (.head _) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l21_56.P) (Q := []) trivial) hW hB
theorem b21_312 : E.Bad 21 438 (40, 1, 470149659) 312 := DC.bad_split facts (a := ⟨1189, 3, 5, 1⟩) (by rfl) (fun p => ([[[], [], [], [], [], [375, 377, 4749], [], []], [], [[], [], [], [4135, 4136, 6322], [], [], [], []]] : List (List (List Nat))).getD p []) (by decide +kernel)
  (fun p hp hne x J hI hx hEx hD hl hW hB => match p, hp, hne, hEx with
  | 0, _, hne, hEx => DC.bad_leaf geo8 facts cap optIn refl8 (L := l21_57) false false (fun h => absurd h (by decide)) k21_57 (n := 21) (N := 3509) (B := 438) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v21_86 (.tail _ (.head _)) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (exA_sound (Ex0 := [[], [], [], [], [], [375, 377, 4749], [], []]) (Ex := [[], [], [], [], [], [375, 377, 4749], [], []]) (S := []) (by decide +kernel) hEx (cntS_mem (S := []) trivial)) hD hl (cntP_zip (P := l21_57.P) (Q := []) trivial) hW hB
  | 1, _, hne, hEx => absurd rfl hne
  | 2, _, hne, hEx => DC.bad_leaf geo8 facts cap optIn refl8 (L := l21_58) false false (fun h => absurd h (by decide)) k21_58 (n := 21) (N := 3509) (B := 438) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v21_87 (.head _) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (exA_sound (Ex0 := [[], [], [], [4135, 4136, 6322], [], [], [], []]) (Ex := [[], [], [], [4135, 4136, 6322], [], [], [], []]) (S := []) (by decide +kernel) hEx (cntS_mem (S := []) trivial)) hD hl (cntP_zip (P := l21_58.P) (Q := []) trivial) hW hB)
theorem b21_118 : E.Bad 21 438 (40, 1, 470149659) 118 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l21_59) false false (fun h => absurd h (by decide)) k21_59 (n := 21) (N := 221863) (B := 438) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v21_87 (.tail _ (.head _)) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l21_59.P) (Q := []) trivial) hW hB
theorem b21_269 : E.Bad 21 438 (40, 1, 470149659) 269 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l21_59) true false (fun h => absurd h (by decide)) k21_59 (n := 21) (N := 221863) (B := 438) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v21_88 (.head _) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l21_59.P) (Q := []) trivial) hW hB
theorem b21_103 : E.Bad 21 438 (40, 1, 470149659) 103 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l21_60) false false (fun h => absurd h (by decide)) k21_60 (n := 21) (N := 3501) (B := 438) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v21_88 (.tail _ (.head _)) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l21_60.P) (Q := []) trivial) hW hB
theorem b21_254 : E.Bad 21 438 (40, 1, 470149659) 254 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l21_60) true false (fun h => absurd h (by decide)) k21_60 (n := 21) (N := 3501) (B := 438) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v21_89 (.head _) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l21_60.P) (Q := []) trivial) hW hB
theorem b21_45 : E.Bad 21 438 (40, 1, 470149659) 45 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l21_61) false true (fun _ => rfl) k21_61 (n := 21) (N := 1) (B := 438) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v21_89 (.tail _ (.head _)) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l21_61.P) (Q := []) trivial) hW hB
theorem b21_196 : E.Bad 21 438 (40, 1, 470149659) 196 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l21_61) true true (fun _ => rfl) k21_61 (n := 21) (N := 1) (B := 438) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v21_90 (.head _) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l21_61.P) (Q := []) trivial) hW hB
theorem b21_19 : E.Bad 21 438 (40, 1, 470149659) 19 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l21_62) false false (fun h => absurd h (by decide)) k21_62 (n := 21) (N := 3400) (B := 438) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v21_90 (.tail _ (.head _)) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l21_62.P) (Q := []) trivial) hW hB
theorem b21_170 : E.Bad 21 438 (40, 1, 470149659) 170 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l21_62) true false (fun h => absurd h (by decide)) k21_62 (n := 21) (N := 3400) (B := 438) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v21_91 (.head _) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l21_62.P) (Q := []) trivial) hW hB
theorem b21_81 : E.Bad 21 438 (40, 1, 470149659) 81 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l21_63) false false (fun h => absurd h (by decide)) k21_63 (n := 21) (N := 3486) (B := 438) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v21_91 (.tail _ (.head _)) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l21_63.P) (Q := []) trivial) hW hB
theorem b21_232 : E.Bad 21 438 (40, 1, 470149659) 232 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l21_63) true false (fun h => absurd h (by decide)) k21_63 (n := 21) (N := 3486) (B := 438) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v21_92 (.head _) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l21_63.P) (Q := []) trivial) hW hB
theorem b21_0 : E.Bad 21 438 (40, 1, 470149659) 0 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l21_64) false false (fun h => absurd h (by decide)) k21_64 (n := 21) (N := 221704) (B := 438) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v21_92 (.tail _ (.head _)) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l21_64.P) (Q := []) trivial) hW hB
theorem b21_151 : E.Bad 21 438 (40, 1, 470149659) 151 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l21_64) true false (fun h => absurd h (by decide)) k21_64 (n := 21) (N := 221704) (B := 438) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v21_93 (.head _) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l21_64.P) (Q := []) trivial) hW hB
theorem b21_55 : E.Bad 21 438 (40, 1, 470149659) 55 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l21_65) false true (fun _ => rfl) k21_65 (n := 21) (N := 1) (B := 438) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v21_93 (.tail _ (.head _)) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l21_65.P) (Q := []) trivial) hW hB
theorem b21_206 : E.Bad 21 438 (40, 1, 470149659) 206 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l21_65) true true (fun _ => rfl) k21_65 (n := 21) (N := 1) (B := 438) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v21_94 (.head _) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l21_65.P) (Q := []) trivial) hW hB
theorem b21_27 : E.Bad 21 438 (40, 1, 470149659) 27 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l21_66) false false (fun h => absurd h (by decide)) k21_66 (n := 21) (N := 3426) (B := 438) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v21_94 (.tail _ (.head _)) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l21_66.P) (Q := []) trivial) hW hB
theorem b21_178 : E.Bad 21 438 (40, 1, 470149659) 178 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l21_66) true false (fun h => absurd h (by decide)) k21_66 (n := 21) (N := 3426) (B := 438) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v21_95 (.head _) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l21_66.P) (Q := []) trivial) hW hB
theorem b21_72 : E.Bad 21 438 (40, 1, 470149659) 72 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l21_67) false false (fun h => absurd h (by decide)) k21_67 (n := 21) (N := 3506) (B := 438) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v21_95 (.tail _ (.head _)) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l21_67.P) (Q := []) trivial) hW hB
theorem b21_223 : E.Bad 21 438 (40, 1, 470149659) 223 := fun x J hI hx _ hD hl hW hB =>
  DC.bad_leaf geo8 facts cap optIn refl8 (L := l21_67) true false (fun h => absurd h (by decide)) k21_67 (n := 21) (N := 3506) (B := 438) (by decide +kernel) rfl (Q := []) rfl (by decide +kernel) v21_96 (.head _) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx (fun _ _ => List.not_mem_nil) hD hl (cntP_zip (P := l21_67.P) (Q := []) trivial) hW hB
end BookCrossing.K8.Small1.E21
