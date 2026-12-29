import BookCrossing.K8.Len.N7.Cert
import BookCrossing.K8.Len.N7.S1
import BookCrossing.K8.Len.N7.S19
import BookCrossing.K8.Len.N7.S21
import BookCrossing.K8.Len.N7.S23
import BookCrossing.K8.Len.N7.S32
import BookCrossing.K8.Len.N7.S35
import BookCrossing.K8.Len.N7.S5
namespace BookCrossing.K8.Len.N7
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

def q192 : List RI := [⟨131, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨132, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨133, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨134, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨2319, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨2320, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r192 : E.rootsT (s19.El false) q192 = true := by decide +kernel
theorem g192 : ∀ c, c ∈ q192.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r192 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c19 false x T hl z19 hT
def q193 : List RI := [⟨2052, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨2053, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨2054, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨4239, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨5697, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r193 : E.rootsT (s19.El true) q193 = true := by decide +kernel
theorem g193 : ∀ c, c ∈ q193.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r193 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c19 true x T hl z19 hT
def q194 : List RI := [⟨284, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r194 : E.rootsT (s35.El false) q194 = true := by decide +kernel
theorem g194 : ∀ c, c ∈ q194.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := fun c hc => by
  obtain rfl : c = 284 := by simpa [q194] using hc
  exact FC.gd_root (r := ⟨284, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r194 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s35.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c35 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z35 hJ
def q195 : List RI := [⟨5436, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r195 : E.rootsT (s35.El true) q195 = true := by decide +kernel
theorem g195 : ∀ c, c ∈ q195.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := fun c hc => by
  obtain rfl : c = 5436 := by simpa [q195] using hc
  exact FC.gd_root (r := ⟨5436, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r195 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s35.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c35 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z35 hJ
def q196 : List RI := [⟨328, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r196 : E.rootsT (s32.El false) q196 = true := by decide +kernel
theorem g196 : ∀ c, c ∈ q196.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r196 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c32 false x T hl z32 hT
def q197 : List RI := [⟨2157, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨3600, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨3601, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨3602, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨4329, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r197 : E.rootsT (s23.El true) q197 = true := by decide +kernel
theorem g197 : ∀ c, c ∈ q197.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r197 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c23 true x T hl z23 hT
def q198 : List RI := [⟨400, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨403, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨2103, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨2587, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨4774, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r198 : E.rootsT (s23.El false) q198 = true := by decide +kernel
theorem g198 : ∀ c, c ∈ q198.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r198 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c23 false x T hl z23 hT
def q199 : List RI := [⟨365, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r199 : E.rootsT (s5.El false) q199 = true := by decide +kernel
theorem g199 : ∀ c, c ∈ q199.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := fun c hc => by
  obtain rfl : c = 365 := by simpa [q199] using hc
  exact FC.gd_root (r := ⟨365, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r199 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s5.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c5 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z5 hJ
def q200 : List RI := [⟨5463, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r200 : E.rootsT (s5.El true) q200 = true := by decide +kernel
theorem g200 : ∀ c, c ∈ q200.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := fun c hc => by
  obtain rfl : c = 5463 := by simpa [q200] using hc
  exact FC.gd_root (r := ⟨5463, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r200 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s5.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c5 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z5 hJ
def q201 : List RI := [⟨366, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨367, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨2554, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨2839, [(12, 1, 20423523)], [((12, 1, 31125496), 6)]⟩, ⟨4741, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨5026, [(12, 1, 20423523)], [((12, 1, 31125496), 6)]⟩]
theorem r201 : E.rootsT (s21.El false) q201 = true := by decide +kernel
theorem g201 : ∀ c, c ∈ q201.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r201 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c21 false x T hl z21 hT
def q202 : List RI := [⟨1818, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨1820, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨2989, [(12, 1, 20423523)], [((12, 1, 31125496), 2)]⟩, ⟨2990, [(12, 1, 20423523)], [((12, 1, 31125496), 2)]⟩, ⟨4005, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨4007, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r202 : E.rootsT (s21.El true) q202 = true := by decide +kernel
theorem g202 : ∀ c, c ∈ q202.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r202 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c21 true x T hl z21 hT
def q203 : List RI := [⟨368, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r203 : E.rootsT (s1.El false) q203 = true := by decide +kernel
theorem g203 : ∀ c, c ∈ q203.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := fun c hc => by
  obtain rfl : c = 368 := by simpa [q203] using hc
  exact FC.gd_root (r := ⟨368, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r203 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s1.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c1 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z1 hJ
/-- the page functions of the roots in this file -/
def R16 : List Nat := q192.map RI.c ++ (q193.map RI.c ++ (q194.map RI.c ++ (q195.map RI.c ++ (q196.map RI.c ++ (q197.map RI.c ++ (q198.map RI.c ++ (q199.map RI.c ++ (q200.map RI.c ++ (q201.map RI.c ++ (q202.map RI.c ++ (q203.map RI.c)))))))))))
theorem G16 : ∀ c, c ∈ R16 → FC.Gd E (12, 1, 20423523) 7 31 c := mem_app g192 (mem_app g193 (mem_app g194 (mem_app g195 (mem_app g196 (mem_app g197 (mem_app g198 (mem_app g199 (mem_app g200 (mem_app g201 (mem_app g202 (g203)))))))))))
end BookCrossing.K8.Len.N7
