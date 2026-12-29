import BookCrossing.K8.Len.N13.Cert
import BookCrossing.K8.Len.N13.S37
import BookCrossing.K8.Len.N13.S8
namespace BookCrossing.K8.Len.N13
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

def q240 : List RI := [⟨1128, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r240 : E.rootsT (s37.El false) q240 = true := by decide +kernel
theorem g240 : ∀ c, c ∈ q240.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := fun c hc => by
  obtain rfl : c = 1128 := by simpa [q240] using hc
  exact FC.gd_root (r := ⟨1128, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r240 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s37.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c37 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z37 hJ
def q241 : List RI := [⟨1416, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r241 : E.rootsT (s37.El true) q241 = true := by decide +kernel
theorem g241 : ∀ c, c ∈ q241.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := fun c hc => by
  obtain rfl : c = 1416 := by simpa [q241] using hc
  exact FC.gd_root (r := ⟨1416, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r241 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s37.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c37 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z37 hJ
def q242 : List RI := [⟨1131, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r242 : E.rootsT (s8.El false) q242 = true := by decide +kernel
theorem g242 : ∀ c, c ∈ q242.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := fun c hc => by
  obtain rfl : c = 1131 := by simpa [q242] using hc
  exact FC.gd_root (r := ⟨1131, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r242 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s8.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c8 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z8 hJ
/-- the page functions of the roots in this file -/
def R20 : List Nat := q240.map RI.c ++ (q241.map RI.c ++ (q242.map RI.c))
theorem G20 : ∀ c, c ∈ R20 → FC.Gd E (24, 1, 22871629) 13 149 c := mem_app g240 (mem_app g241 (g242))
end BookCrossing.K8.Len.N13
