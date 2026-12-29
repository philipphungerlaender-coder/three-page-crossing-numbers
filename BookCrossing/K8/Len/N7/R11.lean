import BookCrossing.K8.Len.N7.Cert
import BookCrossing.K8.Len.N7.S18
import BookCrossing.K8.Len.N7.S20
import BookCrossing.K8.Len.N7.S27
import BookCrossing.K8.Len.N7.S3
namespace BookCrossing.K8.Len.N7
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

def q132 : List RI := [⟨3159, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r132 : E.rootsT (s3.El true) q132 = true := by decide +kernel
theorem g132 : ∀ c, c ∈ q132.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := fun c hc => by
  obtain rfl : c = 3159 := by simpa [q132] using hc
  exact FC.gd_root (r := ⟨3159, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r132 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s3.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c3 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z3 hJ
def q133 : List RI := [⟨27, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨28, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨29, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨117, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨118, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨119, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r133 : E.rootsT (s18.El false) q133 = true := by decide +kernel
theorem g133 : ∀ c, c ∈ q133.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r133 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c18 false x T hl z18 hT
def q134 : List RI := [⟨2304, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨4491, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r134 : E.rootsT (s18.El false) q134 = true := by decide +kernel
theorem g134 : ∀ c, c ∈ q134.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r134 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c18 false x T hl z18 hT
def q135 : List RI := [⟨81, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨351, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨352, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨353, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨2268, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨2538, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r135 : E.rootsT (s18.El true) q135 = true := by decide +kernel
theorem g135 : ∀ c, c ∈ q135.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r135 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c18 true x T hl z18 hT
def q136 : List RI := [⟨4455, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨4725, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r136 : E.rootsT (s18.El true) q136 = true := by decide +kernel
theorem g136 : ∀ c, c ∈ q136.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r136 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c18 true x T hl z18 hT
def q137 : List RI := [⟨30, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨31, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨32, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨36, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨37, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨38, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r137 : E.rootsT (s27.El false) q137 = true := by decide +kernel
theorem g137 : ∀ c, c ∈ q137.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r137 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c27 false x T hl z27 hT
def q138 : List RI := [⟨2217, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨2218, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨2219, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r138 : E.rootsT (s27.El false) q138 = true := by decide +kernel
theorem g138 : ∀ c, c ∈ q138.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r138 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c27 false x T hl z27 hT
def q139 : List RI := [⟨324, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨810, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨811, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨2511, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨2997, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨2998, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r139 : E.rootsT (s27.El true) q139 = true := by decide +kernel
theorem g139 : ∀ c, c ∈ q139.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r139 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c27 true x T hl z27 hT
def q140 : List RI := [⟨4698, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨5184, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨5185, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r140 : E.rootsT (s27.El true) q140 = true := by decide +kernel
theorem g140 : ∀ c, c ∈ q140.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r140 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c27 true x T hl z27 hT
def q141 : List RI := [⟨33, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨34, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨35, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨48, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨49, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨50, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r141 : E.rootsT (s20.El false) q141 = true := by decide +kernel
theorem g141 : ∀ c, c ∈ q141.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r141 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c20 false x T hl z20 hT
def q142 : List RI := [⟨51, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨52, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨53, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨215, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨2216, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨2222, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r142 : E.rootsT (s20.El false) q142 = true := by decide +kernel
theorem g142 : ∀ c, c ∈ q142.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r142 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c20 false x T hl z20 hT
def q143 : List RI := [⟨2236, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨2238, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨2239, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨2240, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨2402, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨4409, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r143 : E.rootsT (s20.El false) q143 = true := by decide +kernel
theorem g143 : ∀ c, c ∈ q143.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r143 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c20 false x T hl z20 hT
/-- the page functions of the roots in this file -/
def R11 : List Nat := q132.map RI.c ++ (q133.map RI.c ++ (q134.map RI.c ++ (q135.map RI.c ++ (q136.map RI.c ++ (q137.map RI.c ++ (q138.map RI.c ++ (q139.map RI.c ++ (q140.map RI.c ++ (q141.map RI.c ++ (q142.map RI.c ++ (q143.map RI.c)))))))))))
theorem G11 : ∀ c, c ∈ R11 → FC.Gd E (12, 1, 20423523) 7 31 c := mem_app g132 (mem_app g133 (mem_app g134 (mem_app g135 (mem_app g136 (mem_app g137 (mem_app g138 (mem_app g139 (mem_app g140 (mem_app g141 (mem_app g142 (g143)))))))))))
end BookCrossing.K8.Len.N7
