import BookCrossing.K8.Len.N11.Cert
import BookCrossing.K8.Len.N11.S0
import BookCrossing.K8.Len.N11.S10
import BookCrossing.K8.Len.N11.S17
import BookCrossing.K8.Len.N11.S22
import BookCrossing.K8.Len.N11.S8
namespace BookCrossing.K8.Len.N11
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

def q204 : List RI := [⟨1054, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨1056, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨1057, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨1058, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨5430, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨5431, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩]
theorem r204 : E.rootsT (s17.El false) q204 = true := by decide +kernel
theorem g204 : ∀ c, c ∈ q204.map RI.c → FC.Gd E (20, 1, 21438725) 11 100 c := FC.gd_set facts geo8 num r204 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c17 false x T hl z17 hT
def q205 : List RI := [⟨5432, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩]
theorem r205 : E.rootsT (s17.El false) q205 = true := by decide +kernel
theorem g205 : ∀ c, c ∈ q205.map RI.c → FC.Gd E (20, 1, 21438725) 11 100 c := FC.gd_set facts geo8 num r205 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c17 false x T hl z17 hT
def q206 : List RI := [⟨368, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩]
theorem r206 : E.rootsT (s0.El false) q206 = true := by decide +kernel
theorem g206 : ∀ c, c ∈ q206.map RI.c → FC.Gd E (20, 1, 21438725) 11 100 c := fun c hc => by
  obtain rfl : c = 368 := by simpa [q206] using hc
  exact FC.gd_root (r := ⟨368, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r206 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s0.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c0 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z0 hJ
def q207 : List RI := [⟨1055, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩]
theorem r207 : E.rootsT (s10.El false) q207 = true := by decide +kernel
theorem g207 : ∀ c, c ∈ q207.map RI.c → FC.Gd E (20, 1, 21438725) 11 100 c := fun c hc => by
  obtain rfl : c = 1055 := by simpa [q207] using hc
  exact FC.gd_root (r := ⟨1055, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r207 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s10.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c10 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z10 hJ
def q208 : List RI := [⟨4413, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩]
theorem r208 : E.rootsT (s10.El true) q208 = true := by decide +kernel
theorem g208 : ∀ c, c ∈ q208.map RI.c → FC.Gd E (20, 1, 21438725) 11 100 c := fun c hc => by
  obtain rfl : c = 4413 := by simpa [q208] using hc
  exact FC.gd_root (r := ⟨4413, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r208 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s10.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c10 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z10 hJ
def q209 : List RI := [⟨1094, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩]
theorem r209 : E.rootsT (s22.El false) q209 = true := by decide +kernel
theorem g209 : ∀ c, c ∈ q209.map RI.c → FC.Gd E (20, 1, 21438725) 11 100 c := FC.gd_set facts geo8 num r209 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c22 false x T hl z22 hT
def q210 : List RI := [⟨1131, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩]
theorem r210 : E.rootsT (s8.El false) q210 = true := by decide +kernel
theorem g210 : ∀ c, c ∈ q210.map RI.c → FC.Gd E (20, 1, 21438725) 11 100 c := fun c hc => by
  obtain rfl : c = 1131 := by simpa [q210] using hc
  exact FC.gd_root (r := ⟨1131, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r210 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s8.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c8 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z8 hJ
/-- the page functions of the roots in this file -/
def R17 : List Nat := q204.map RI.c ++ (q205.map RI.c ++ (q206.map RI.c ++ (q207.map RI.c ++ (q208.map RI.c ++ (q209.map RI.c ++ (q210.map RI.c))))))
theorem G17 : ∀ c, c ∈ R17 → FC.Gd E (20, 1, 21438725) 11 100 c := mem_app g204 (mem_app g205 (mem_app g206 (mem_app g207 (mem_app g208 (mem_app g209 (g210))))))
end BookCrossing.K8.Len.N11
