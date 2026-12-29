import BookCrossing.K8.Len.N7.Cert
import BookCrossing.K8.Len.N7.S10
import BookCrossing.K8.Len.N7.S34
namespace BookCrossing.K8.Len.N7
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

def q180 : List RI := [⟨406, [(12, 1, 20423523)], [((12, 1, 31125496), 3)]⟩, ⟨407, [(12, 1, 20423523)], [((12, 1, 31125496), 3)]⟩, ⟨1104, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨1138, [(12, 1, 20423523)], [((12, 1, 31125496), 3)]⟩, ⟨1192, [(12, 1, 20423523)], [((12, 1, 31125496), 3)]⟩, ⟨1193, [(12, 1, 20423523)], [((12, 1, 31125496), 3)]⟩]
theorem r180 : E.rootsT (s10.El false) q180 = true := by decide +kernel
theorem g180 : ∀ c, c ∈ q180.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r180 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c10 false x T hl z10 hT
def q181 : List RI := [⟨1194, [(12, 1, 20423523)], [((12, 1, 31125496), 3)]⟩, ⟨1195, [(12, 1, 20423523)], [((12, 1, 31125496), 3)]⟩, ⟨1196, [(12, 1, 20423523)], [((12, 1, 31125496), 3)]⟩, ⟨2593, [(12, 1, 20423523)], [((12, 1, 31125496), 3)]⟩, ⟨2594, [(12, 1, 20423523)], [((12, 1, 31125496), 3)]⟩, ⟨3325, [(12, 1, 20423523)], [((12, 1, 31125496), 3)]⟩]
theorem r181 : E.rootsT (s10.El false) q181 = true := by decide +kernel
theorem g181 : ∀ c, c ∈ q181.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r181 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c10 false x T hl z10 hT
def q182 : List RI := [⟨3378, [(12, 1, 20423523)], [((12, 1, 31125496), 3)]⟩, ⟨3379, [(12, 1, 20423523)], [((12, 1, 31125496), 3)]⟩, ⟨3380, [(12, 1, 20423523)], [((12, 1, 31125496), 3)]⟩, ⟨4780, [(12, 1, 20423523)], [((12, 1, 31125496), 3)]⟩, ⟨4781, [(12, 1, 20423523)], [((12, 1, 31125496), 3)]⟩, ⟨5478, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r182 : E.rootsT (s10.El false) q182 = true := by decide +kernel
theorem g182 : ∀ c, c ∈ q182.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r182 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c10 false x T hl z10 hT
def q183 : List RI := [⟨5512, [(12, 1, 20423523)], [((12, 1, 31125496), 3)]⟩, ⟨5565, [(12, 1, 20423523)], [((12, 1, 31125496), 3)]⟩, ⟨5566, [(12, 1, 20423523)], [((12, 1, 31125496), 3)]⟩, ⟨5567, [(12, 1, 20423523)], [((12, 1, 31125496), 3)]⟩, ⟨5568, [(12, 1, 20423523)], [((12, 1, 31125496), 3)]⟩, ⟨5569, [(12, 1, 20423523)], [((12, 1, 31125496), 3)]⟩]
theorem r183 : E.rootsT (s10.El false) q183 = true := by decide +kernel
theorem g183 : ∀ c, c ∈ q183.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r183 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c10 false x T hl z10 hT
def q184 : List RI := [⟨5570, [(12, 1, 20423523)], [((12, 1, 31125496), 3)]⟩]
theorem r184 : E.rootsT (s10.El false) q184 = true := by decide +kernel
theorem g184 : ∀ c, c ∈ q184.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r184 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c10 false x T hl z10 hT
def q185 : List RI := [⟨958, [(12, 1, 20423523)], [((12, 1, 31125496), 5)]⟩, ⟨959, [(12, 1, 20423523)], [((12, 1, 31125496), 5)]⟩, ⟨1686, [(12, 1, 20423523)], [((12, 1, 31125496), 5)]⟩, ⟨1688, [(12, 1, 20423523)], [((12, 1, 31125496), 5)]⟩, ⟨2064, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨2066, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r185 : E.rootsT (s10.El true) q185 = true := by decide +kernel
theorem g185 : ∀ c, c ∈ q185.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r185 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c10 true x T hl z10 hT
def q186 : List RI := [⟨2250, [(12, 1, 20423523)], [((12, 1, 31125496), 5)]⟩, ⟨2251, [(12, 1, 20423523)], [((12, 1, 31125496), 5)]⟩, ⟨2252, [(12, 1, 20423523)], [((12, 1, 31125496), 5)]⟩, ⟨2982, [(12, 1, 20423523)], [((12, 1, 31125496), 5)]⟩, ⟨2983, [(12, 1, 20423523)], [((12, 1, 31125496), 5)]⟩, ⟨2984, [(12, 1, 20423523)], [((12, 1, 31125496), 5)]⟩]
theorem r186 : E.rootsT (s10.El true) q186 = true := by decide +kernel
theorem g186 : ∀ c, c ∈ q186.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r186 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c10 true x T hl z10 hT
def q187 : List RI := [⟨3144, [(12, 1, 20423523)], [((12, 1, 31125496), 5)]⟩, ⟨3145, [(12, 1, 20423523)], [((12, 1, 31125496), 5)]⟩, ⟨3146, [(12, 1, 20423523)], [((12, 1, 31125496), 5)]⟩, ⟨3873, [(12, 1, 20423523)], [((12, 1, 31125496), 5)]⟩, ⟨3875, [(12, 1, 20423523)], [((12, 1, 31125496), 5)]⟩, ⟨4437, [(12, 1, 20423523)], [((12, 1, 31125496), 5)]⟩]
theorem r187 : E.rootsT (s10.El true) q187 = true := by decide +kernel
theorem g187 : ∀ c, c ∈ q187.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r187 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c10 true x T hl z10 hT
def q188 : List RI := [⟨4438, [(12, 1, 20423523)], [((12, 1, 31125496), 5)]⟩, ⟨4439, [(12, 1, 20423523)], [((12, 1, 31125496), 5)]⟩, ⟨5331, [(12, 1, 20423523)], [((12, 1, 31125496), 5)]⟩, ⟨5332, [(12, 1, 20423523)], [((12, 1, 31125496), 5)]⟩, ⟨5333, [(12, 1, 20423523)], [((12, 1, 31125496), 5)]⟩, ⟨6060, [(12, 1, 20423523)], [((12, 1, 31125496), 5)]⟩]
theorem r188 : E.rootsT (s10.El true) q188 = true := by decide +kernel
theorem g188 : ∀ c, c ∈ q188.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r188 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c10 true x T hl z10 hT
def q189 : List RI := [⟨6062, [(12, 1, 20423523)], [((12, 1, 31125496), 5)]⟩]
theorem r189 : E.rootsT (s10.El true) q189 = true := by decide +kernel
theorem g189 : ∀ c, c ∈ q189.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r189 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c10 true x T hl z10 hT
def q190 : List RI := [⟨129, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨130, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r190 : E.rootsT (s34.El false) q190 = true := by decide +kernel
theorem g190 : ∀ c, c ∈ q190.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r190 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c34 false x T hl z34 hT
def q191 : List RI := [⟨1323, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨3510, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r191 : E.rootsT (s34.El true) q191 = true := by decide +kernel
theorem g191 : ∀ c, c ∈ q191.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r191 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c34 true x T hl z34 hT
/-- the page functions of the roots in this file -/
def R15 : List Nat := q180.map RI.c ++ (q181.map RI.c ++ (q182.map RI.c ++ (q183.map RI.c ++ (q184.map RI.c ++ (q185.map RI.c ++ (q186.map RI.c ++ (q187.map RI.c ++ (q188.map RI.c ++ (q189.map RI.c ++ (q190.map RI.c ++ (q191.map RI.c)))))))))))
theorem G15 : ∀ c, c ∈ R15 → FC.Gd E (12, 1, 20423523) 7 31 c := mem_app g180 (mem_app g181 (mem_app g182 (mem_app g183 (mem_app g184 (mem_app g185 (mem_app g186 (mem_app g187 (mem_app g188 (mem_app g189 (mem_app g190 (g191)))))))))))
end BookCrossing.K8.Len.N7
