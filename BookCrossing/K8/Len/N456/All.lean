import BookCrossing.K8.Len.N456.R0
import BookCrossing.K8.Len.N456.R1
import BookCrossing.K8.Len.N456.R2
import BookCrossing.K8.Len.N456.R3
import BookCrossing.K8.Len.N456.R4
import BookCrossing.K8.Len.N456.R5
import BookCrossing.K8.Len.N456.R6
import BookCrossing.K8.Len.N456.R7
import BookCrossing.K8.Len.N456.R8
import BookCrossing.K8.Len.N456.R9
import BookCrossing.K8.Len.N456.R10
import BookCrossing.K8.Len.N456.R11
import BookCrossing.K8.Len.N456.R12
import BookCrossing.K8.Len.N456.R13
import BookCrossing.K8.Len.N456.R14
import BookCrossing.K8.Len.N456.R15
import BookCrossing.K8.Len.N456.R16
import BookCrossing.K8.Len.N456.R17
import BookCrossing.K8.Len.N456.R18
/-! Lists of 4, 5 and 6 types that miss a part of every cluster have more than 1, 8 and 17 crossings. -/
namespace BookCrossing.K8.Len.N456
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

def R : List Nat := R0 ++ (R1 ++ (R2 ++ (R3 ++ (R4 ++ (R5 ++ (R6 ++ (R7 ++ (R8 ++ (R9 ++ (R10 ++ (R11 ++ (R12 ++ (R13 ++ (R14 ++ (R15 ++ (R16 ++ (R17 ++ (R18))))))))))))))))))
theorem cov : FC.coverT E R = true := by decide +kernel
theorem all4 (T : List (Ty 8)) (hT : MissL opt T) (hl : T.length = 4) : 1 < pairs (fun x y => (Ty.co x y : Int)) T :=
  FC.all_lists (C := E) (R := R) facts clu opt3 num4 cov (mem_app G4_0 (mem_app G4_1 (mem_app G4_2 (mem_app G4_3 (mem_app G4_4 (mem_app G4_5 (mem_app G4_6 (mem_app G4_7 (mem_app G4_8 (mem_app G4_9 (mem_app G4_10 (mem_app G4_11 (mem_app G4_12 (mem_app G4_13 (mem_app G4_14 (mem_app G4_15 (mem_app G4_16 (mem_app G4_17 (G4_18))))))))))))))))))) T hT hl
theorem all5 (T : List (Ty 8)) (hT : MissL opt T) (hl : T.length = 5) : 8 < pairs (fun x y => (Ty.co x y : Int)) T :=
  FC.all_lists (C := E) (R := R) facts clu opt3 num5 cov (mem_app G5_0 (mem_app G5_1 (mem_app G5_2 (mem_app G5_3 (mem_app G5_4 (mem_app G5_5 (mem_app G5_6 (mem_app G5_7 (mem_app G5_8 (mem_app G5_9 (mem_app G5_10 (mem_app G5_11 (mem_app G5_12 (mem_app G5_13 (mem_app G5_14 (mem_app G5_15 (mem_app G5_16 (mem_app G5_17 (G5_18))))))))))))))))))) T hT hl
theorem all6 (T : List (Ty 8)) (hT : MissL opt T) (hl : T.length = 6) : 17 < pairs (fun x y => (Ty.co x y : Int)) T :=
  FC.all_lists (C := E) (R := R) facts clu opt3 num6 cov (mem_app G6_0 (mem_app G6_1 (mem_app G6_2 (mem_app G6_3 (mem_app G6_4 (mem_app G6_5 (mem_app G6_6 (mem_app G6_7 (mem_app G6_8 (mem_app G6_9 (mem_app G6_10 (mem_app G6_11 (mem_app G6_12 (mem_app G6_13 (mem_app G6_14 (mem_app G6_15 (mem_app G6_16 (mem_app G6_17 (G6_18))))))))))))))))))) T hT hl
end BookCrossing.K8.Len.N456
