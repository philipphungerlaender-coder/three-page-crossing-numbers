import BookCrossing.K8.Len.N7.Cert
import BookCrossing.K8.Len.N7.S0
import BookCrossing.K8.Len.N7.S20
import BookCrossing.K8.Len.N7.S30
import BookCrossing.K8.Len.N7.S4
import BookCrossing.K8.Len.N7.S7
namespace BookCrossing.K8.Len.N7
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

def q144 : List RI := [⟨4423, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨4425, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨4426, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨4427, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨4589, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r144 : E.rootsT (s20.El false) q144 = true := by decide +kernel
theorem g144 : ∀ c, c ∈ q144.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r144 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c20 false x T hl z20 hT
def q145 : List RI := [⟨1296, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨1539, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨2025, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨2026, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨2027, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨3483, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r145 : E.rootsT (s20.El true) q145 = true := by decide +kernel
theorem g145 : ∀ c, c ∈ q145.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r145 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c20 true x T hl z20 hT
def q146 : List RI := [⟨3484, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨3485, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨3726, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨4212, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨4213, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨4214, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r146 : E.rootsT (s20.El true) q146 = true := by decide +kernel
theorem g146 : ∀ c, c ∈ q146.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r146 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c20 true x T hl z20 hT
def q147 : List RI := [⟨4456, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨5670, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨5913, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨5914, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨5915, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨6399, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r147 : E.rootsT (s20.El true) q147 = true := by decide +kernel
theorem g147 : ∀ c, c ∈ q147.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r147 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c20 true x T hl z20 hT
def q148 : List RI := [⟨6400, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨6401, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨6453, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨6454, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨6455, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r148 : E.rootsT (s20.El true) q148 = true := by decide +kernel
theorem g148 : ∀ c, c ∈ q148.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r148 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c20 true x T hl z20 hT
def q149 : List RI := [⟨39, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r149 : E.rootsT (s7.El false) q149 = true := by decide +kernel
theorem g149 : ∀ c, c ∈ q149.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := fun c hc => by
  obtain rfl : c = 39 := by simpa [q149] using hc
  exact FC.gd_root (r := ⟨39, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r149 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s7.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c7 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z7 hJ
def q150 : List RI := [⟨1053, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r150 : E.rootsT (s7.El true) q150 = true := by decide +kernel
theorem g150 : ∀ c, c ∈ q150.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := fun c hc => by
  obtain rfl : c = 1053 := by simpa [q150] using hc
  exact FC.gd_root (r := ⟨1053, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r150 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s7.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c7 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z7 hJ
def q151 : List RI := [⟨40, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r151 : E.rootsT (s0.El false) q151 = true := by decide +kernel
theorem g151 : ∀ c, c ∈ q151.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := fun c hc => by
  obtain rfl : c = 40 := by simpa [q151] using hc
  exact FC.gd_root (r := ⟨40, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r151 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s0.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c0 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z0 hJ
def q152 : List RI := [⟨41, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r152 : E.rootsT (s4.El false) q152 = true := by decide +kernel
theorem g152 : ∀ c, c ∈ q152.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := fun c hc => by
  obtain rfl : c = 41 := by simpa [q152] using hc
  exact FC.gd_root (r := ⟨41, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r152 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s4.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c4 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z4 hJ
def q153 : List RI := [⟨5427, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r153 : E.rootsT (s4.El true) q153 = true := by decide +kernel
theorem g153 : ∀ c, c ∈ q153.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := fun c hc => by
  obtain rfl : c = 5427 := by simpa [q153] using hc
  exact FC.gd_root (r := ⟨5427, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r153 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s4.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c4 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z4 hJ
def q154 : List RI := [⟨42, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨43, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r154 : E.rootsT (s30.El false) q154 = true := by decide +kernel
theorem g154 : ∀ c, c ∈ q154.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r154 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c30 false x T hl z30 hT
def q155 : List RI := [⟨1782, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨3969, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r155 : E.rootsT (s30.El true) q155 = true := by decide +kernel
theorem g155 : ∀ c, c ∈ q155.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r155 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c30 true x T hl z30 hT
/-- the page functions of the roots in this file -/
def R12 : List Nat := q144.map RI.c ++ (q145.map RI.c ++ (q146.map RI.c ++ (q147.map RI.c ++ (q148.map RI.c ++ (q149.map RI.c ++ (q150.map RI.c ++ (q151.map RI.c ++ (q152.map RI.c ++ (q153.map RI.c ++ (q154.map RI.c ++ (q155.map RI.c)))))))))))
theorem G12 : ∀ c, c ∈ R12 → FC.Gd E (12, 1, 20423523) 7 31 c := mem_app g144 (mem_app g145 (mem_app g146 (mem_app g147 (mem_app g148 (mem_app g149 (mem_app g150 (mem_app g151 (mem_app g152 (mem_app g153 (mem_app g154 (g155)))))))))))
end BookCrossing.K8.Len.N7
