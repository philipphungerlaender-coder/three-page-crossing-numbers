import BookCrossing.K8.Len.N8.Cert
import BookCrossing.K8.Len.N8.S18
import BookCrossing.K8.Len.N8.S21
import BookCrossing.K8.Len.N8.S22
import BookCrossing.K8.Len.N8.S27
import BookCrossing.K8.Len.N8.S39
namespace BookCrossing.K8.Len.N8
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

def q132 : List RI := [⟨2993, [(14, 1, 20637447)], [((14, 1, 29314627), 3)]⟩, ⟨4455, [(14, 1, 20637447)], [((14, 1, 29314627), 1)]⟩, ⟨4456, [(14, 1, 20637447)], [((14, 1, 29314627), 1)]⟩, ⟨4459, [(14, 1, 20637447)], [((14, 1, 29314627), 1)]⟩, ⟨4702, [(14, 1, 20637447)], [((14, 1, 29314627), 1)]⟩, ⟨4703, [(14, 1, 20637447)], [((14, 1, 29314627), 1)]⟩]
theorem r132 : E.rootsT (s18.El false) q132 = true := by decide +kernel
theorem g132 : ∀ c, c ∈ q132.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := FC.gd_set facts geo8 num r132 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c18 false x T hl z18 hT
def q133 : List RI := [⟨30, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨31, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨32, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨2217, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨2218, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨2219, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩]
theorem r133 : E.rootsT (s39.El false) q133 = true := by decide +kernel
theorem g133 : ∀ c, c ∈ q133.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := FC.gd_set facts geo8 num r133 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c39 false x T hl z39 hT
def q134 : List RI := [⟨810, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨811, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨2997, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨2998, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨5184, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨5185, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩]
theorem r134 : E.rootsT (s39.El true) q134 = true := by decide +kernel
theorem g134 : ∀ c, c ∈ q134.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := FC.gd_set facts geo8 num r134 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c39 true x T hl z39 hT
def q135 : List RI := [⟨360, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨361, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨362, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨2549, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨3255, [(14, 1, 20637447)], [((14, 1, 29314627), 2)]⟩, ⟨3256, [(14, 1, 20637447)], [((14, 1, 29314627), 2)]⟩]
theorem r135 : E.rootsT (s21.El false) q135 = true := by decide +kernel
theorem g135 : ∀ c, c ∈ q135.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := FC.gd_set facts geo8 num r135 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c21 false x T hl z21 hT
def q136 : List RI := [⟨4736, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨5442, [(14, 1, 20637447)], [((14, 1, 29314627), 2)]⟩, ⟨5443, [(14, 1, 20637447)], [((14, 1, 29314627), 2)]⟩]
theorem r136 : E.rootsT (s21.El false) q136 = true := by decide +kernel
theorem g136 : ∀ c, c ∈ q136.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := FC.gd_set facts geo8 num r136 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c21 false x T hl z21 hT
def q137 : List RI := [⟨1741, [(14, 1, 20637447)], [((14, 1, 29314627), 6)]⟩, ⟨1742, [(14, 1, 20637447)], [((14, 1, 29314627), 6)]⟩, ⟨2547, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨3928, [(14, 1, 20637447)], [((14, 1, 29314627), 6)]⟩, ⟨3929, [(14, 1, 20637447)], [((14, 1, 29314627), 6)]⟩, ⟨4734, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩]
theorem r137 : E.rootsT (s21.El true) q137 = true := by decide +kernel
theorem g137 : ∀ c, c ∈ q137.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := FC.gd_set facts geo8 num r137 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c21 true x T hl z21 hT
def q138 : List RI := [⟨4735, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩]
theorem r138 : E.rootsT (s21.El true) q138 = true := by decide +kernel
theorem g138 : ∀ c, c ∈ q138.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := FC.gd_set facts geo8 num r138 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c21 true x T hl z21 hT
def q139 : List RI := [⟨1818, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨1820, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨2151, [(14, 1, 20637447)], [((14, 1, 29314627), 4)]⟩, ⟨3591, [(14, 1, 20637447)], [((14, 1, 29314627), 4)]⟩, ⟨3592, [(14, 1, 20637447)], [((14, 1, 29314627), 4)]⟩, ⟨3593, [(14, 1, 20637447)], [((14, 1, 29314627), 4)]⟩]
theorem r139 : E.rootsT (s22.El true) q139 = true := by decide +kernel
theorem g139 : ∀ c, c ∈ q139.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := FC.gd_set facts geo8 num r139 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c22 true x T hl z22 hT
def q140 : List RI := [⟨4005, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨4007, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨4338, [(14, 1, 20637447)], [((14, 1, 29314627), 4)]⟩, ⟨4339, [(14, 1, 20637447)], [((14, 1, 29314627), 4)]⟩, ⟨4340, [(14, 1, 20637447)], [((14, 1, 29314627), 4)]⟩, ⟨6525, [(14, 1, 20637447)], [((14, 1, 29314627), 4)]⟩]
theorem r140 : E.rootsT (s22.El true) q140 = true := by decide +kernel
theorem g140 : ∀ c, c ∈ q140.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := FC.gd_set facts geo8 num r140 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c22 true x T hl z22 hT
def q141 : List RI := [⟨157, [(14, 1, 20637447)], [((14, 1, 29314627), 4)]⟩, ⟨366, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨367, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨645, [(14, 1, 20637447)], [((14, 1, 29314627), 4)]⟩, ⟨646, [(14, 1, 20637447)], [((14, 1, 29314627), 4)]⟩, ⟨647, [(14, 1, 20637447)], [((14, 1, 29314627), 4)]⟩]
theorem r141 : E.rootsT (s22.El false) q141 = true := by decide +kernel
theorem g141 : ∀ c, c ∈ q141.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := FC.gd_set facts geo8 num r141 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c22 false x T hl z22 hT
def q142 : List RI := [⟨2344, [(14, 1, 20637447)], [((14, 1, 29314627), 4)]⟩, ⟨2554, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨2833, [(14, 1, 20637447)], [((14, 1, 29314627), 4)]⟩, ⟨4531, [(14, 1, 20637447)], [((14, 1, 29314627), 4)]⟩, ⟨4741, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨5020, [(14, 1, 20637447)], [((14, 1, 29314627), 4)]⟩]
theorem r142 : E.rootsT (s22.El false) q142 = true := by decide +kernel
theorem g142 : ∀ c, c ∈ q142.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := FC.gd_set facts geo8 num r142 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c22 false x T hl z22 hT
def q143 : List RI := [⟨36, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨37, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨38, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩]
theorem r143 : E.rootsT (s27.El false) q143 = true := by decide +kernel
theorem g143 : ∀ c, c ∈ q143.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := FC.gd_set facts geo8 num r143 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c27 false x T hl z27 hT
/-- the page functions of the roots in this file -/
def R11 : List Nat := q132.map RI.c ++ (q133.map RI.c ++ (q134.map RI.c ++ (q135.map RI.c ++ (q136.map RI.c ++ (q137.map RI.c ++ (q138.map RI.c ++ (q139.map RI.c ++ (q140.map RI.c ++ (q141.map RI.c ++ (q142.map RI.c ++ (q143.map RI.c)))))))))))
theorem G11 : ∀ c, c ∈ R11 → FC.Gd E (14, 1, 20637447) 8 45 c := mem_app g132 (mem_app g133 (mem_app g134 (mem_app g135 (mem_app g136 (mem_app g137 (mem_app g138 (mem_app g139 (mem_app g140 (mem_app g141 (mem_app g142 (g143)))))))))))
end BookCrossing.K8.Len.N8
