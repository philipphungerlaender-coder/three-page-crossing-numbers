import BookCrossing.K8.Len.N10.Cert
import BookCrossing.K8.Len.N10.S10
import BookCrossing.K8.Len.N10.S5
import BookCrossing.K8.Len.N10.S7
namespace BookCrossing.K8.Len.N10
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

def q132 : List RI := [⟨332, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨1077, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨1078, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨1095, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨1096, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨1104, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩]
theorem r132 : E.rootsT (s7.El false) q132 = true := by decide +kernel
theorem g132 : ∀ c, c ∈ q132.map RI.c → FC.Gd E (18, 1, 21608641) 10 79 c := FC.gd_set facts geo8 num r132 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c7 false x T hl z7 hT
def q133 : List RI := [⟨3264, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨3265, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨3282, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨3283, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨4776, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨5451, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩]
theorem r133 : E.rootsT (s7.El false) q133 = true := by decide +kernel
theorem g133 : ∀ c, c ∈ q133.map RI.c → FC.Gd E (18, 1, 21608641) 10 79 c := FC.gd_set facts geo8 num r133 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c7 false x T hl z7 hT
def q134 : List RI := [⟨5452, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨5469, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩]
theorem r134 : E.rootsT (s7.El false) q134 = true := by decide +kernel
theorem g134 : ∀ c, c ∈ q134.map RI.c → FC.Gd E (18, 1, 21608641) 10 79 c := FC.gd_set facts geo8 num r134 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c7 false x T hl z7 hT
def q135 : List RI := [⟨1821, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨1822, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨1823, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨1983, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨1984, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨1985, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩]
theorem r135 : E.rootsT (s7.El true) q135 = true := by decide +kernel
theorem g135 : ∀ c, c ∈ q135.map RI.c → FC.Gd E (18, 1, 21608641) 10 79 c := FC.gd_set facts geo8 num r135 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c7 true x T hl z7 hT
def q136 : List RI := [⟨2064, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨2144, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨4008, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨4009, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨4170, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨4171, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩]
theorem r136 : E.rootsT (s7.El true) q136 = true := by decide +kernel
theorem g136 : ∀ c, c ∈ q136.map RI.c → FC.Gd E (18, 1, 21608641) 10 79 c := FC.gd_set facts geo8 num r136 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c7 true x T hl z7 hT
def q137 : List RI := [⟨4172, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨5868, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩]
theorem r137 : E.rootsT (s7.El true) q137 = true := by decide +kernel
theorem g137 : ∀ c, c ∈ q137.map RI.c → FC.Gd E (18, 1, 21608641) 10 79 c := FC.gd_set facts geo8 num r137 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c7 true x T hl z7 hT
def q138 : List RI := [⟨228, [(18, 1, 21608641)], [((18, 1, 26677905), 5)]⟩, ⟨230, [(18, 1, 21608641)], [((18, 1, 26677905), 5)]⟩, ⟨1089, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨3276, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨3348, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨5463, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩]
theorem r138 : E.rootsT (s10.El true) q138 = true := by decide +kernel
theorem g138 : ∀ c, c ∈ q138.map RI.c → FC.Gd E (18, 1, 21608641) 10 79 c := FC.gd_set facts geo8 num r138 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c10 true x T hl z10 hT
def q139 : List RI := [⟨6304, [(18, 1, 21608641)], [((18, 1, 26677905), 5)]⟩]
theorem r139 : E.rootsT (s10.El true) q139 = true := by decide +kernel
theorem g139 : ∀ c, c ∈ q139.map RI.c → FC.Gd E (18, 1, 21608641) 10 79 c := FC.gd_set facts geo8 num r139 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c10 true x T hl z10 hT
def q140 : List RI := [⟨148, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨360, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨363, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨364, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨365, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨1094, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩]
theorem r140 : E.rootsT (s10.El false) q140 = true := by decide +kernel
theorem g140 : ∀ c, c ∈ q140.map RI.c → FC.Gd E (18, 1, 21608641) 10 79 c := FC.gd_set facts geo8 num r140 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c10 false x T hl z10 hT
def q141 : List RI := [⟨1188, [(18, 1, 21608641)], [((18, 1, 26677905), 3)]⟩, ⟨3392, [(18, 1, 21608641)], [((18, 1, 26677905), 3)]⟩, ⟨5562, [(18, 1, 21608641)], [((18, 1, 26677905), 3)]⟩]
theorem r141 : E.rootsT (s10.El false) q141 = true := by decide +kernel
theorem g141 : ∀ c, c ∈ q141.map RI.c → FC.Gd E (18, 1, 21608641) 10 79 c := FC.gd_set facts geo8 num r141 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c10 false x T hl z10 hT
def q142 : List RI := [⟨12, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨13, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨14, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨17, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨499, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨525, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩]
theorem r142 : E.rootsT (s5.El false) q142 = true := by decide +kernel
theorem g142 : ∀ c, c ∈ q142.map RI.c → FC.Gd E (18, 1, 21608641) 10 79 c := FC.gd_set facts geo8 num r142 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c5 false x T hl z5 hT
def q143 : List RI := [⟨526, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨527, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨1740, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨1980, [(18, 1, 21608641)], [((18, 1, 26677905), 4)]⟩, ⟨2199, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨2204, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩]
theorem r143 : E.rootsT (s5.El false) q143 = true := by decide +kernel
theorem g143 : ∀ c, c ∈ q143.map RI.c → FC.Gd E (18, 1, 21608641) 10 79 c := FC.gd_set facts geo8 num r143 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c5 false x T hl z5 hT
/-- the page functions of the roots in this file -/
def R11 : List Nat := q132.map RI.c ++ (q133.map RI.c ++ (q134.map RI.c ++ (q135.map RI.c ++ (q136.map RI.c ++ (q137.map RI.c ++ (q138.map RI.c ++ (q139.map RI.c ++ (q140.map RI.c ++ (q141.map RI.c ++ (q142.map RI.c ++ (q143.map RI.c)))))))))))
theorem G11 : ∀ c, c ∈ R11 → FC.Gd E (18, 1, 21608641) 10 79 c := mem_app g132 (mem_app g133 (mem_app g134 (mem_app g135 (mem_app g136 (mem_app g137 (mem_app g138 (mem_app g139 (mem_app g140 (mem_app g141 (mem_app g142 (g143)))))))))))
end BookCrossing.K8.Len.N10
