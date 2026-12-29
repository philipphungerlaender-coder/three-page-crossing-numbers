import BookCrossing.K8.Len.N10.Cert
import BookCrossing.K8.Len.N10.S1
import BookCrossing.K8.Len.N10.S4
namespace BookCrossing.K8.Len.N10
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

def q168 : List RI := [⟨2296, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨2297, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨2303, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨2304, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨2305, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨2306, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩]
theorem r168 : E.rootsT (s4.El false) q168 = true := by decide +kernel
theorem g168 : ∀ c, c ∈ q168.map RI.c → FC.Gd E (18, 1, 21608641) 10 79 c := FC.gd_set facts geo8 num r168 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c4 false x T hl z4 hT
def q169 : List RI := [⟨2310, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨2311, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨2312, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨3527, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨4143, [(18, 1, 21608641)], [((18, 1, 26677905), 5)]⟩, ⟨4145, [(18, 1, 21608641)], [((18, 1, 26677905), 5)]⟩]
theorem r169 : E.rootsT (s4.El false) q169 = true := by decide +kernel
theorem g169 : ∀ c, c ∈ q169.map RI.c → FC.Gd E (18, 1, 21608641) 10 79 c := FC.gd_set facts geo8 num r169 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c4 false x T hl z4 hT
def q170 : List RI := [⟨4484, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨4491, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨4492, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨4493, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨4498, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨4499, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩]
theorem r170 : E.rootsT (s4.El false) q170 = true := by decide +kernel
theorem g170 : ∀ c, c ∈ q170.map RI.c → FC.Gd E (18, 1, 21608641) 10 79 c := FC.gd_set facts geo8 num r170 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c4 false x T hl z4 hT
def q171 : List RI := [⟨5949, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩]
theorem r171 : E.rootsT (s4.El false) q171 = true := by decide +kernel
theorem g171 : ∀ c, c ∈ q171.map RI.c → FC.Gd E (18, 1, 21608641) 10 79 c := FC.gd_set facts geo8 num r171 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c4 false x T hl z4 hT
def q172 : List RI := [⟨351, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨352, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨353, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨359, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨996, [(18, 1, 21608641)], [((18, 1, 26677905), 3)]⟩, ⟨997, [(18, 1, 21608641)], [((18, 1, 26677905), 3)]⟩]
theorem r172 : E.rootsT (s4.El true) q172 = true := by decide +kernel
theorem g172 : ∀ c, c ∈ q172.map RI.c → FC.Gd E (18, 1, 21608641) 10 79 c := FC.gd_set facts geo8 num r172 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c4 true x T hl z4 hT
def q173 : List RI := [⟨1809, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨1810, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨2295, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨2538, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨2539, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨2540, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩]
theorem r173 : E.rootsT (s4.El true) q173 = true := by decide +kernel
theorem g173 : ∀ c, c ∈ q173.map RI.c → FC.Gd E (18, 1, 21608641) 10 79 c := FC.gd_set facts geo8 num r173 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c4 true x T hl z4 hT
def q174 : List RI := [⟨2871, [(18, 1, 21608641)], [((18, 1, 26677905), 1)]⟩, ⟨3996, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨3997, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨3998, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨4482, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨4483, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩]
theorem r174 : E.rootsT (s4.El true) q174 = true := by decide +kernel
theorem g174 : ∀ c, c ∈ q174.map RI.c → FC.Gd E (18, 1, 21608641) 10 79 c := FC.gd_set facts geo8 num r174 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c4 true x T hl z4 hT
def q175 : List RI := [⟨4725, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨4726, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨4727, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨5058, [(18, 1, 21608641)], [((18, 1, 26677905), 1)]⟩, ⟨5940, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨5941, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩]
theorem r175 : E.rootsT (s4.El true) q175 = true := by decide +kernel
theorem g175 : ∀ c, c ∈ q175.map RI.c → FC.Gd E (18, 1, 21608641) 10 79 c := FC.gd_set facts geo8 num r175 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c4 true x T hl z4 hT
def q176 : List RI := [⟨6183, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨6184, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨6185, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨6205, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩]
theorem r176 : E.rootsT (s4.El true) q176 = true := by decide +kernel
theorem g176 : ∀ c, c ∈ q176.map RI.c → FC.Gd E (18, 1, 21608641) 10 79 c := FC.gd_set facts geo8 num r176 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c4 true x T hl z4 hT
def q177 : List RI := [⟨111, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨113, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨120, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨122, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨129, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨131, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩]
theorem r177 : E.rootsT (s1.El false) q177 = true := by decide +kernel
theorem g177 : ∀ c, c ∈ q177.map RI.c → FC.Gd E (18, 1, 21608641) 10 79 c := FC.gd_set facts geo8 num r177 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c1 false x T hl z1 hT
def q178 : List RI := [⟨851, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨854, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨2121, [(18, 1, 21608641)], [((18, 1, 26677905), 5)]⟩, ⟨2122, [(18, 1, 21608641)], [((18, 1, 26677905), 5)]⟩, ⟨2123, [(18, 1, 21608641)], [((18, 1, 26677905), 5)]⟩, ⟨2299, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩]
theorem r178 : E.rootsT (s1.El false) q178 = true := by decide +kernel
theorem g178 : ∀ c, c ∈ q178.map RI.c → FC.Gd E (18, 1, 21608641) 10 79 c := FC.gd_set facts geo8 num r178 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c1 false x T hl z1 hT
def q179 : List RI := [⟨2300, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨3038, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨3041, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨4494, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨5225, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨5228, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩]
theorem r179 : E.rootsT (s1.El false) q179 = true := by decide +kernel
theorem g179 : ∀ c, c ∈ q179.map RI.c → FC.Gd E (18, 1, 21608641) 10 79 c := FC.gd_set facts geo8 num r179 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c1 false x T hl z1 hT
/-- the page functions of the roots in this file -/
def R14 : List Nat := q168.map RI.c ++ (q169.map RI.c ++ (q170.map RI.c ++ (q171.map RI.c ++ (q172.map RI.c ++ (q173.map RI.c ++ (q174.map RI.c ++ (q175.map RI.c ++ (q176.map RI.c ++ (q177.map RI.c ++ (q178.map RI.c ++ (q179.map RI.c)))))))))))
theorem G14 : ∀ c, c ∈ R14 → FC.Gd E (18, 1, 21608641) 10 79 c := mem_app g168 (mem_app g169 (mem_app g170 (mem_app g171 (mem_app g172 (mem_app g173 (mem_app g174 (mem_app g175 (mem_app g176 (mem_app g177 (mem_app g178 (g179)))))))))))
end BookCrossing.K8.Len.N10
