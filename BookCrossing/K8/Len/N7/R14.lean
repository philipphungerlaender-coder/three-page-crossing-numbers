import BookCrossing.K8.Len.N7.Cert
import BookCrossing.K8.Len.N7.S16
import BookCrossing.K8.Len.N7.S2
import BookCrossing.K8.Len.N7.S22
import BookCrossing.K8.Len.N7.S31
import BookCrossing.K8.Len.N7.S6
import BookCrossing.K8.Len.N7.S9
namespace BookCrossing.K8.Len.N7
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

def q168 : List RI := [⟨3592, [(12, 1, 20423523)], [((12, 1, 31125496), 4)]⟩, ⟨3593, [(12, 1, 20423523)], [((12, 1, 31125496), 4)]⟩, ⟨3606, [(12, 1, 20423523)], [((12, 1, 31125496), 4)]⟩, ⟨3607, [(12, 1, 20423523)], [((12, 1, 31125496), 4)]⟩, ⟨3616, [(12, 1, 20423523)], [((12, 1, 31125496), 4)]⟩, ⟨3617, [(12, 1, 20423523)], [((12, 1, 31125496), 4)]⟩]
theorem r168 : E.rootsT (s16.El false) q168 = true := by decide +kernel
theorem g168 : ∀ c, c ∈ q168.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r168 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c16 false x T hl z16 hT
def q169 : List RI := [⟨4117, [(12, 1, 20423523)], [((12, 1, 31125496), 5)]⟩, ⟨4846, [(12, 1, 20423523)], [((12, 1, 31125496), 5)]⟩, ⟨4847, [(12, 1, 20423523)], [((12, 1, 31125496), 5)]⟩, ⟨5576, [(12, 1, 20423523)], [((12, 1, 31125496), 5)]⟩, ⟨6304, [(12, 1, 20423523)], [((12, 1, 31125496), 5)]⟩]
theorem r169 : E.rootsT (s16.El false) q169 = true := by decide +kernel
theorem g169 : ∀ c, c ∈ q169.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r169 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c16 false x T hl z16 hT
def q170 : List RI := [⟨94, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨95, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r170 : E.rootsT (s31.El false) q170 = true := by decide +kernel
theorem g170 : ∀ c, c ∈ q170.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r170 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c31 false x T hl z31 hT
def q171 : List RI := [⟨5373, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r171 : E.rootsT (s31.El true) q171 = true := by decide +kernel
theorem g171 : ∀ c, c ∈ q171.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r171 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c31 true x T hl z31 hT
def q172 : List RI := [⟨120, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨852, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨3039, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨5226, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r172 : E.rootsT (s9.El false) q172 = true := by decide +kernel
theorem g172 : ∀ c, c ∈ q172.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r172 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c9 false x T hl z9 hT
def q173 : List RI := [⟨1080, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨1812, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨1813, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨1814, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r173 : E.rootsT (s9.El true) q173 = true := by decide +kernel
theorem g173 : ∀ c, c ∈ q173.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r173 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c9 true x T hl z9 hT
def q174 : List RI := [⟨122, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r174 : E.rootsT (s2.El false) q174 = true := by decide +kernel
theorem g174 : ∀ c, c ∈ q174.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := fun c hc => by
  obtain rfl : c = 122 := by simpa [q174] using hc
  exact FC.gd_root (r := ⟨122, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r174 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s2.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c2 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z2 hJ
def q175 : List RI := [⟨5454, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r175 : E.rootsT (s2.El true) q175 = true := by decide +kernel
theorem g175 : ∀ c, c ∈ q175.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := fun c hc => by
  obtain rfl : c = 5454 := by simpa [q175] using hc
  exact FC.gd_root (r := ⟨5454, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r175 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s2.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c2 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z2 hJ
def q176 : List RI := [⟨123, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨124, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r176 : E.rootsT (s22.El false) q176 = true := by decide +kernel
theorem g176 : ∀ c, c ∈ q176.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r176 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c22 false x T hl z22 hT
def q177 : List RI := [⟨1809, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨3996, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r177 : E.rootsT (s22.El true) q177 = true := by decide +kernel
theorem g177 : ∀ c, c ∈ q177.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r177 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c22 true x T hl z22 hT
def q178 : List RI := [⟨125, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r178 : E.rootsT (s6.El false) q178 = true := by decide +kernel
theorem g178 : ∀ c, c ∈ q178.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := fun c hc => by
  obtain rfl : c = 125 := by simpa [q178] using hc
  exact FC.gd_root (r := ⟨125, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r178 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s6.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c6 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z6 hJ
def q179 : List RI := [⟨6183, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r179 : E.rootsT (s6.El true) q179 = true := by decide +kernel
theorem g179 : ∀ c, c ∈ q179.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := fun c hc => by
  obtain rfl : c = 6183 := by simpa [q179] using hc
  exact FC.gd_root (r := ⟨6183, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r179 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s6.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c6 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z6 hJ
/-- the page functions of the roots in this file -/
def R14 : List Nat := q168.map RI.c ++ (q169.map RI.c ++ (q170.map RI.c ++ (q171.map RI.c ++ (q172.map RI.c ++ (q173.map RI.c ++ (q174.map RI.c ++ (q175.map RI.c ++ (q176.map RI.c ++ (q177.map RI.c ++ (q178.map RI.c ++ (q179.map RI.c)))))))))))
theorem G14 : ∀ c, c ∈ R14 → FC.Gd E (12, 1, 20423523) 7 31 c := mem_app g168 (mem_app g169 (mem_app g170 (mem_app g171 (mem_app g172 (mem_app g173 (mem_app g174 (mem_app g175 (mem_app g176 (mem_app g177 (mem_app g178 (g179)))))))))))
end BookCrossing.K8.Len.N7
