import BookCrossing.K8.Len.N8.Cert
import BookCrossing.K8.Len.N8.S10
import BookCrossing.K8.Len.N8.S37
import BookCrossing.K8.Len.N8.S43
import BookCrossing.K8.Len.N8.S45
namespace BookCrossing.K8.Len.N8
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

def q228 : List RI := [⟨1173, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩]
theorem r228 : E.rootsT (s45.El true) q228 = true := by decide +kernel
theorem g228 : ∀ c, c ∈ q228.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := fun c hc => by
  obtain rfl : c = 1173 := by simpa [q228] using hc
  exact FC.gd_root (r := ⟨1173, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r228 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s45.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c45 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z45 hJ
def q229 : List RI := [⟨1122, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩]
theorem r229 : E.rootsT (s43.El false) q229 = true := by decide +kernel
theorem g229 : ∀ c, c ∈ q229.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := fun c hc => by
  obtain rfl : c = 1122 := by simpa [q229] using hc
  exact FC.gd_root (r := ⟨1122, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r229 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s43.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c43 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z43 hJ
def q230 : List RI := [⟨1902, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩]
theorem r230 : E.rootsT (s43.El true) q230 = true := by decide +kernel
theorem g230 : ∀ c, c ∈ q230.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := fun c hc => by
  obtain rfl : c = 1902 := by simpa [q230] using hc
  exact FC.gd_root (r := ⟨1902, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r230 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s43.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c43 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z43 hJ
def q231 : List RI := [⟨1128, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩]
theorem r231 : E.rootsT (s37.El false) q231 = true := by decide +kernel
theorem g231 : ∀ c, c ∈ q231.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := fun c hc => by
  obtain rfl : c = 1128 := by simpa [q231] using hc
  exact FC.gd_root (r := ⟨1128, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r231 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s37.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c37 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z37 hJ
def q232 : List RI := [⟨1416, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩]
theorem r232 : E.rootsT (s37.El true) q232 = true := by decide +kernel
theorem g232 : ∀ c, c ∈ q232.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := fun c hc => by
  obtain rfl : c = 1416 := by simpa [q232] using hc
  exact FC.gd_root (r := ⟨1416, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r232 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s37.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c37 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z37 hJ
def q233 : List RI := [⟨1131, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩]
theorem r233 : E.rootsT (s10.El false) q233 = true := by decide +kernel
theorem g233 : ∀ c, c ∈ q233.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := fun c hc => by
  obtain rfl : c = 1131 := by simpa [q233] using hc
  exact FC.gd_root (r := ⟨1131, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r233 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s10.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c10 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z10 hJ
/-- the page functions of the roots in this file -/
def R19 : List Nat := q228.map RI.c ++ (q229.map RI.c ++ (q230.map RI.c ++ (q231.map RI.c ++ (q232.map RI.c ++ (q233.map RI.c)))))
theorem G19 : ∀ c, c ∈ R19 → FC.Gd E (14, 1, 20637447) 8 45 c := mem_app g228 (mem_app g229 (mem_app g230 (mem_app g231 (mem_app g232 (g233)))))
end BookCrossing.K8.Len.N8
