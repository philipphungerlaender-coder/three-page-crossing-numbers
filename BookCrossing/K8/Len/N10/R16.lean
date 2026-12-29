import BookCrossing.K8.Len.N10.Cert
import BookCrossing.K8.Len.N10.S13
import BookCrossing.K8.Len.N10.S8
namespace BookCrossing.K8.Len.N10
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

def q192 : List RI := [⟨2590, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨4047, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨4048, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨4777, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨6234, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨6235, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩]
theorem r192 : E.rootsT (s8.El false) q192 = true := by decide +kernel
theorem g192 : ∀ c, c ∈ q192.map RI.c → FC.Gd E (18, 1, 21608641) 10 79 c := FC.gd_set facts geo8 num r192 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c8 false x T hl z8 hT
def q193 : List RI := [⟨2142, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨2143, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨2149, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨2150, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨4329, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨4330, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩]
theorem r193 : E.rootsT (s8.El true) q193 = true := by decide +kernel
theorem g193 : ∀ c, c ∈ q193.map RI.c → FC.Gd E (18, 1, 21608641) 10 79 c := FC.gd_set facts geo8 num r193 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c8 true x T hl z8 hT
def q194 : List RI := [⟨4331, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨4332, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨4335, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨4336, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨4337, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩]
theorem r194 : E.rootsT (s8.El true) q194 = true := by decide +kernel
theorem g194 : ∀ c, c ∈ q194.map RI.c → FC.Gd E (18, 1, 21608641) 10 79 c := FC.gd_set facts geo8 num r194 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c8 true x T hl z8 hT
def q195 : List RI := [⟨1054, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩]
theorem r195 : E.rootsT (s13.El false) q195 = true := by decide +kernel
theorem g195 : ∀ c, c ∈ q195.map RI.c → FC.Gd E (18, 1, 21608641) 10 79 c := FC.gd_set facts geo8 num r195 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c13 false x T hl z13 hT
/-- the page functions of the roots in this file -/
def R16 : List Nat := q192.map RI.c ++ (q193.map RI.c ++ (q194.map RI.c ++ (q195.map RI.c)))
theorem G16 : ∀ c, c ∈ R16 → FC.Gd E (18, 1, 21608641) 10 79 c := mem_app g192 (mem_app g193 (mem_app g194 (g195)))
end BookCrossing.K8.Len.N10
