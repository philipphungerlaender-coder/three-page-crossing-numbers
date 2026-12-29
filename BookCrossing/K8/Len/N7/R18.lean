import BookCrossing.K8.Len.N7.Cert
import BookCrossing.K8.Len.N7.S11
import BookCrossing.K8.Len.N7.S24
import BookCrossing.K8.Len.N7.S29
import BookCrossing.K8.Len.N7.S36
namespace BookCrossing.K8.Len.N7
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

def q216 : List RI := [⟨402, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨889, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨1122, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨1123, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨1128, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨1131, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r216 : E.rootsT (s11.El false) q216 = true := by decide +kernel
theorem g216 : ∀ c, c ∈ q216.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r216 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c11 false x T hl z11 hT
def q217 : List RI := [⟨1132, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r217 : E.rootsT (s11.El false) q217 = true := by decide +kernel
theorem g217 : ∀ c, c ∈ q217.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r217 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c11 false x T hl z11 hT
def q218 : List RI := [⟨1416, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨1902, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨2142, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨4089, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨4323, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨4332, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r218 : E.rootsT (s11.El true) q218 = true := by decide +kernel
theorem g218 : ∀ c, c ∈ q218.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r218 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c11 true x T hl z11 hT
def q219 : List RI := [⟨484, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r219 : E.rootsT (s29.El false) q219 = true := by decide +kernel
theorem g219 : ∀ c, c ∈ q219.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r219 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c29 false x T hl z29 hT
def q220 : List RI := [⟨4356, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r220 : E.rootsT (s29.El true) q220 = true := by decide +kernel
theorem g220 : ∀ c, c ∈ q220.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r220 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c29 true x T hl z29 hT
def q221 : List RI := [⟨1821, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨4008, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r221 : E.rootsT (s24.El true) q221 = true := by decide +kernel
theorem g221 : ∀ c, c ∈ q221.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r221 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c24 true x T hl z24 hT
def q222 : List RI := [⟨1095, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨1096, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r222 : E.rootsT (s24.El false) q222 = true := by decide +kernel
theorem g222 : ∀ c, c ∈ q222.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r222 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c24 false x T hl z24 hT
def q223 : List RI := [⟨860, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r223 : E.rootsT (s36.El false) q223 = true := by decide +kernel
theorem g223 : ∀ c, c ∈ q223.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r223 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c36 false x T hl z36 hT
/-- the page functions of the roots in this file -/
def R18 : List Nat := q216.map RI.c ++ (q217.map RI.c ++ (q218.map RI.c ++ (q219.map RI.c ++ (q220.map RI.c ++ (q221.map RI.c ++ (q222.map RI.c ++ (q223.map RI.c)))))))
theorem G18 : ∀ c, c ∈ R18 → FC.Gd E (12, 1, 20423523) 7 31 c := mem_app g216 (mem_app g217 (mem_app g218 (mem_app g219 (mem_app g220 (mem_app g221 (mem_app g222 (g223)))))))
end BookCrossing.K8.Len.N7
