import BookCrossing.K8.Len.N9.Cert
import BookCrossing.K8.Len.N9.S36
import BookCrossing.K8.Len.N9.S47
import BookCrossing.K8.Len.N9.S9
namespace BookCrossing.K8.Len.N9
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

def q240 : List RI := [⟨1122, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r240 : E.rootsT (s47.El false) q240 = true := by decide +kernel
theorem g240 : ∀ c, c ∈ q240.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := fun c hc => by
  obtain rfl : c = 1122 := by simpa [q240] using hc
  exact FC.gd_root (r := ⟨1122, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r240 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s47.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c47 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z47 hJ
def q241 : List RI := [⟨1902, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r241 : E.rootsT (s47.El true) q241 = true := by decide +kernel
theorem g241 : ∀ c, c ∈ q241.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := fun c hc => by
  obtain rfl : c = 1902 := by simpa [q241] using hc
  exact FC.gd_root (r := ⟨1902, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r241 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s47.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c47 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z47 hJ
def q242 : List RI := [⟨1128, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r242 : E.rootsT (s36.El false) q242 = true := by decide +kernel
theorem g242 : ∀ c, c ∈ q242.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := fun c hc => by
  obtain rfl : c = 1128 := by simpa [q242] using hc
  exact FC.gd_root (r := ⟨1128, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r242 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s36.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c36 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z36 hJ
def q243 : List RI := [⟨1416, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r243 : E.rootsT (s36.El true) q243 = true := by decide +kernel
theorem g243 : ∀ c, c ∈ q243.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := fun c hc => by
  obtain rfl : c = 1416 := by simpa [q243] using hc
  exact FC.gd_root (r := ⟨1416, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r243 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s36.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c36 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z36 hJ
def q244 : List RI := [⟨1131, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r244 : E.rootsT (s9.El false) q244 = true := by decide +kernel
theorem g244 : ∀ c, c ∈ q244.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := fun c hc => by
  obtain rfl : c = 1131 := by simpa [q244] using hc
  exact FC.gd_root (r := ⟨1131, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r244 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s9.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c9 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z9 hJ
/-- the page functions of the roots in this file -/
def R20 : List Nat := q240.map RI.c ++ (q241.map RI.c ++ (q242.map RI.c ++ (q243.map RI.c ++ (q244.map RI.c))))
theorem G20 : ∀ c, c ∈ R20 → FC.Gd E (16, 1, 21157684) 9 61 c := mem_app g240 (mem_app g241 (mem_app g242 (mem_app g243 (g244))))
end BookCrossing.K8.Len.N9
