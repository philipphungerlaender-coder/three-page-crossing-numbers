import BookCrossing.K8.Len.N7.R0
import BookCrossing.K8.Len.N7.R1
import BookCrossing.K8.Len.N7.R2
import BookCrossing.K8.Len.N7.R3
import BookCrossing.K8.Len.N7.R4
import BookCrossing.K8.Len.N7.R5
import BookCrossing.K8.Len.N7.R6
import BookCrossing.K8.Len.N7.R7
import BookCrossing.K8.Len.N7.R8
import BookCrossing.K8.Len.N7.R9
import BookCrossing.K8.Len.N7.R10
import BookCrossing.K8.Len.N7.R11
import BookCrossing.K8.Len.N7.R12
import BookCrossing.K8.Len.N7.R13
import BookCrossing.K8.Len.N7.R14
import BookCrossing.K8.Len.N7.R15
import BookCrossing.K8.Len.N7.R16
import BookCrossing.K8.Len.N7.R17
import BookCrossing.K8.Len.N7.R18
/-! All lists of 7 types that miss a part of every cluster have more than 31 crossings. -/
namespace BookCrossing.K8.Len.N7
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

def R : List Nat := R0 ++ (R1 ++ (R2 ++ (R3 ++ (R4 ++ (R5 ++ (R6 ++ (R7 ++ (R8 ++ (R9 ++ (R10 ++ (R11 ++ (R12 ++ (R13 ++ (R14 ++ (R15 ++ (R16 ++ (R17 ++ (R18))))))))))))))))))
theorem all (T : List (Ty 8)) (hT : MissL opt T) (hl : T.length = 7) : 31 < pairs (fun x y => (Ty.co x y : Int)) T :=
  FC.all_lists (C := E) (R := R) facts clu opt3 num (by decide +kernel) (mem_app G0 (mem_app G1 (mem_app G2 (mem_app G3 (mem_app G4 (mem_app G5 (mem_app G6 (mem_app G7 (mem_app G8 (mem_app G9 (mem_app G10 (mem_app G11 (mem_app G12 (mem_app G13 (mem_app G14 (mem_app G15 (mem_app G16 (mem_app G17 (G18))))))))))))))))))) T hT hl
end BookCrossing.K8.Len.N7
