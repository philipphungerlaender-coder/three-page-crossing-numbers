import BookCrossing.K8.Len.N7.Cert
import BookCrossing.K8.Len.N7.S12
import BookCrossing.K8.Len.N7.S17
import BookCrossing.K8.Len.N7.S33
namespace BookCrossing.K8.Len.N7
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

def q204 : List RI := [⟨374, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r204 : E.rootsT (s33.El false) q204 = true := by decide +kernel
theorem g204 : ∀ c, c ∈ q204.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r204 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c33 false x T hl z33 hT
def q205 : List RI := [⟨5706, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r205 : E.rootsT (s33.El true) q205 = true := by decide +kernel
theorem g205 : ∀ c, c ∈ q205.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r205 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c33 true x T hl z33 hT
def q206 : List RI := [⟨375, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨376, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨1833, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨1834, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨2562, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨2563, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r206 : E.rootsT (s17.El false) q206 = true := by decide +kernel
theorem g206 : ∀ c, c ∈ q206.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r206 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c17 false x T hl z17 hT
def q207 : List RI := [⟨4020, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨4021, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨4749, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r207 : E.rootsT (s17.El false) q207 = true := by decide +kernel
theorem g207 : ∀ c, c ∈ q207.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r207 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c17 false x T hl z17 hT
def q208 : List RI := [⟨2061, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨2062, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨2063, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨2067, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨2068, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨4248, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r208 : E.rootsT (s17.El true) q208 = true := by decide +kernel
theorem g208 : ∀ c, c ∈ q208.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r208 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c17 true x T hl z17 hT
def q209 : List RI := [⟨4249, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨4254, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨4255, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r209 : E.rootsT (s17.El true) q209 = true := by decide +kernel
theorem g209 : ∀ c, c ∈ q209.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r209 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c17 true x T hl z17 hT
def q210 : List RI := [⟨768, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨1497, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨1499, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨1502, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨2220, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨2221, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r210 : E.rootsT (s12.El true) q210 = true := by decide +kernel
theorem g210 : ∀ c, c ∈ q210.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r210 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c12 true x T hl z12 hT
def q211 : List RI := [⟨3684, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨4407, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨4408, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨4416, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨5142, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨5874, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r211 : E.rootsT (s12.El true) q211 = true := by decide +kernel
theorem g211 : ∀ c, c ∈ q211.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r211 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c12 true x T hl z12 hT
def q212 : List RI := [⟨5876, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r212 : E.rootsT (s12.El true) q212 = true := by decide +kernel
theorem g212 : ∀ c, c ∈ q212.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r212 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c12 true x T hl z12 hT
def q213 : List RI := [⟨1054, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨1056, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨1058, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨1059, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨1060, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨1540, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r213 : E.rootsT (s12.El false) q213 = true := by decide +kernel
theorem g213 : ∀ c, c ∈ q213.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r213 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c12 false x T hl z12 hT
def q214 : List RI := [⟨1541, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨1784, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨1790, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨3727, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨3728, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨5433, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r214 : E.rootsT (s12.El false) q214 = true := by decide +kernel
theorem g214 : ∀ c, c ∈ q214.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r214 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c12 false x T hl z12 hT
def q215 : List RI := [⟨6162, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r215 : E.rootsT (s12.El false) q215 = true := by decide +kernel
theorem g215 : ∀ c, c ∈ q215.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r215 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c12 false x T hl z12 hT
/-- the page functions of the roots in this file -/
def R17 : List Nat := q204.map RI.c ++ (q205.map RI.c ++ (q206.map RI.c ++ (q207.map RI.c ++ (q208.map RI.c ++ (q209.map RI.c ++ (q210.map RI.c ++ (q211.map RI.c ++ (q212.map RI.c ++ (q213.map RI.c ++ (q214.map RI.c ++ (q215.map RI.c)))))))))))
theorem G17 : ∀ c, c ∈ R17 → FC.Gd E (12, 1, 20423523) 7 31 c := mem_app g204 (mem_app g205 (mem_app g206 (mem_app g207 (mem_app g208 (mem_app g209 (mem_app g210 (mem_app g211 (mem_app g212 (mem_app g213 (mem_app g214 (g215)))))))))))
end BookCrossing.K8.Len.N7
