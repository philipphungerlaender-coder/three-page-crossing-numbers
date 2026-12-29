import BookCrossing.K8.Len.N7.Cert
import BookCrossing.K8.Len.N7.S14
import BookCrossing.K8.Len.N7.S28
import BookCrossing.K8.Len.N7.S8
namespace BookCrossing.K8.Len.N7
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

def q108 : List RI := [⟨5673, [(12, 1, 22207186)], []⟩, ⟨5679, [(12, 1, 22207186)], []⟩, ⟨5733, [(12, 1, 22207186)], []⟩, ⟨5760, [(12, 1, 22207186)], []⟩, ⟨5778, [(12, 1, 22207186)], []⟩, ⟨5814, [(12, 1, 22207186)], []⟩]
theorem r108 : E.rootsT (fun _ => []) q108 = true := by decide +kernel
theorem g108 : ∀ c, c ∈ q108.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_dead facts geo8 num r108 (by decide +kernel)
def q109 : List RI := [⟨5922, [(12, 1, 22207186)], []⟩, ⟨6021, [(12, 1, 22207186)], []⟩, ⟨6084, [(12, 1, 22207186)], []⟩, ⟨6102, [(12, 1, 22207186)], []⟩, ⟨6111, [(12, 1, 22207186)], []⟩, ⟨6165, [(12, 1, 22207186)], []⟩]
theorem r109 : E.rootsT (fun _ => []) q109 = true := by decide +kernel
theorem g109 : ∀ c, c ∈ q109.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_dead facts geo8 num r109 (by decide +kernel)
def q110 : List RI := [⟨6264, [(12, 1, 22207186)], []⟩]
theorem r110 : E.rootsT (fun _ => []) q110 = true := by decide +kernel
theorem g110 : ∀ c, c ∈ q110.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_dead facts geo8 num r110 (by decide +kernel)
def q111 : List RI := [⟨3279, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r111 : E.rootsT (s28.El true) q111 = true := by decide +kernel
theorem g111 : ∀ c, c ∈ q111.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r111 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c28 true x T hl z28 hT
def q112 : List RI := [⟨1092, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨1093, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨1094, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r112 : E.rootsT (s28.El false) q112 = true := by decide +kernel
theorem g112 : ∀ c, c ∈ q112.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r112 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c28 false x T hl z28 hT
def q113 : List RI := [⟨3, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨4, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨5, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨166, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨167, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨247, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r113 : E.rootsT (s14.El false) q113 = true := by decide +kernel
theorem g113 : ∀ c, c ∈ q113.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r113 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c14 false x T hl z14 hT
def q114 : List RI := [⟨1705, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨2190, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨2191, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨2192, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨2434, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨3892, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r114 : E.rootsT (s14.El false) q114 = true := by decide +kernel
theorem g114 : ∀ c, c ∈ q114.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r114 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c14 false x T hl z14 hT
def q115 : List RI := [⟨4459, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨4540, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨4621, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨6079, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r115 : E.rootsT (s14.El false) q115 = true := by decide +kernel
theorem g115 : ∀ c, c ∈ q115.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r115 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c14 false x T hl z14 hT
def q116 : List RI := [⟨729, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨730, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨2916, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨2917, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨2925, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨2926, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r116 : E.rootsT (s14.El true) q116 = true := by decide +kernel
theorem g116 : ∀ c, c ∈ q116.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r116 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c14 true x T hl z14 hT
def q117 : List RI := [⟨2927, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨2931, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨2932, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨2933, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨2945, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨2970, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r117 : E.rootsT (s14.El true) q117 = true := by decide +kernel
theorem g117 : ∀ c, c ∈ q117.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r117 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c14 true x T hl z14 hT
def q118 : List RI := [⟨2972, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨5103, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨5104, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨5157, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r118 : E.rootsT (s14.El true) q118 = true := by decide +kernel
theorem g118 : ∀ c, c ∈ q118.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r118 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c14 true x T hl z14 hT
def q119 : List RI := [⟨9, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨10, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨11, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨45, [(12, 1, 20423523)], [((12, 1, 31125496), 7)]⟩, ⟨46, [(12, 1, 20423523)], [((12, 1, 31125496), 7)]⟩, ⟨47, [(12, 1, 20423523)], [((12, 1, 31125496), 7)]⟩]
theorem r119 : E.rootsT (s8.El true) q119 = true := by decide +kernel
theorem g119 : ∀ c, c ∈ q119.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r119 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c8 true x T hl z8 hT
/-- the page functions of the roots in this file -/
def R9 : List Nat := q108.map RI.c ++ (q109.map RI.c ++ (q110.map RI.c ++ (q111.map RI.c ++ (q112.map RI.c ++ (q113.map RI.c ++ (q114.map RI.c ++ (q115.map RI.c ++ (q116.map RI.c ++ (q117.map RI.c ++ (q118.map RI.c ++ (q119.map RI.c)))))))))))
theorem G9 : ∀ c, c ∈ R9 → FC.Gd E (12, 1, 20423523) 7 31 c := mem_app g108 (mem_app g109 (mem_app g110 (mem_app g111 (mem_app g112 (mem_app g113 (mem_app g114 (mem_app g115 (mem_app g116 (mem_app g117 (mem_app g118 (g119)))))))))))
end BookCrossing.K8.Len.N7
