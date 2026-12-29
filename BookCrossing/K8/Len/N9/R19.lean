import BookCrossing.K8.Len.N9.Cert
import BookCrossing.K8.Len.N9.S12
import BookCrossing.K8.Len.N9.S15
import BookCrossing.K8.Len.N9.S33
import BookCrossing.K8.Len.N9.S35
import BookCrossing.K8.Len.N9.S44
import BookCrossing.K8.Len.N9.S45
import BookCrossing.K8.Len.N9.S48
namespace BookCrossing.K8.Len.N9
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

def q228 : List RI := [⟨770, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r228 : E.rootsT (s35.El false) q228 = true := by decide +kernel
theorem g228 : ∀ c, c ∈ q228.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := fun c hc => by
  obtain rfl : c = 770 := by simpa [q228] using hc
  exact FC.gd_root (r := ⟨770, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r228 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s35.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c35 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z35 hJ
def q229 : List RI := [⟨5430, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r229 : E.rootsT (s35.El true) q229 = true := by decide +kernel
theorem g229 : ∀ c, c ∈ q229.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := fun c hc => by
  obtain rfl : c = 5430 := by simpa [q229] using hc
  exact FC.gd_root (r := ⟨5430, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r229 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s35.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c35 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z35 hJ
def q230 : List RI := [⟨812, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r230 : E.rootsT (s45.El false) q230 = true := by decide +kernel
theorem g230 : ∀ c, c ∈ q230.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := fun c hc => by
  obtain rfl : c = 812 := by simpa [q230] using hc
  exact FC.gd_root (r := ⟨812, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r230 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s45.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c45 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z45 hJ
def q231 : List RI := [⟨4404, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r231 : E.rootsT (s45.El true) q231 = true := by decide +kernel
theorem g231 : ∀ c, c ∈ q231.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := fun c hc => by
  obtain rfl : c = 4404 := by simpa [q231] using hc
  exact FC.gd_root (r := ⟨4404, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r231 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s45.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c45 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z45 hJ
def q232 : List RI := [⟨1013, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r232 : E.rootsT (s44.El false) q232 = true := by decide +kernel
theorem g232 : ∀ c, c ∈ q232.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := fun c hc => by
  obtain rfl : c = 1013 := by simpa [q232] using hc
  exact FC.gd_root (r := ⟨1013, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r232 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s44.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c44 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z44 hJ
def q233 : List RI := [⟨5439, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r233 : E.rootsT (s44.El true) q233 = true := by decide +kernel
theorem g233 : ∀ c, c ∈ q233.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := fun c hc => by
  obtain rfl : c = 5439 := by simpa [q233] using hc
  exact FC.gd_root (r := ⟨5439, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r233 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s44.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c44 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z44 hJ
def q234 : List RI := [⟨1054, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r234 : E.rootsT (s15.El false) q234 = true := by decide +kernel
theorem g234 : ∀ c, c ∈ q234.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := FC.gd_set facts geo8 num r234 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c15 false x T hl z15 hT
def q235 : List RI := [⟨1055, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r235 : E.rootsT (s12.El false) q235 = true := by decide +kernel
theorem g235 : ∀ c, c ∈ q235.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := fun c hc => by
  obtain rfl : c = 1055 := by simpa [q235] using hc
  exact FC.gd_root (r := ⟨1055, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r235 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s12.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c12 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z12 hJ
def q236 : List RI := [⟨4413, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r236 : E.rootsT (s12.El true) q236 = true := by decide +kernel
theorem g236 : ∀ c, c ∈ q236.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := fun c hc => by
  obtain rfl : c = 4413 := by simpa [q236] using hc
  exact FC.gd_root (r := ⟨4413, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r236 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s12.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c12 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z12 hJ
def q237 : List RI := [⟨1094, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r237 : E.rootsT (s33.El false) q237 = true := by decide +kernel
theorem g237 : ∀ c, c ∈ q237.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := FC.gd_set facts geo8 num r237 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c33 false x T hl z33 hT
def q238 : List RI := [⟨1119, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r238 : E.rootsT (s48.El false) q238 = true := by decide +kernel
theorem g238 : ∀ c, c ∈ q238.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := fun c hc => by
  obtain rfl : c = 1119 := by simpa [q238] using hc
  exact FC.gd_root (r := ⟨1119, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r238 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s48.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c48 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z48 hJ
def q239 : List RI := [⟨1173, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r239 : E.rootsT (s48.El true) q239 = true := by decide +kernel
theorem g239 : ∀ c, c ∈ q239.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := fun c hc => by
  obtain rfl : c = 1173 := by simpa [q239] using hc
  exact FC.gd_root (r := ⟨1173, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r239 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s48.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c48 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z48 hJ
/-- the page functions of the roots in this file -/
def R19 : List Nat := q228.map RI.c ++ (q229.map RI.c ++ (q230.map RI.c ++ (q231.map RI.c ++ (q232.map RI.c ++ (q233.map RI.c ++ (q234.map RI.c ++ (q235.map RI.c ++ (q236.map RI.c ++ (q237.map RI.c ++ (q238.map RI.c ++ (q239.map RI.c)))))))))))
theorem G19 : ∀ c, c ∈ R19 → FC.Gd E (16, 1, 21157684) 9 61 c := mem_app g228 (mem_app g229 (mem_app g230 (mem_app g231 (mem_app g232 (mem_app g233 (mem_app g234 (mem_app g235 (mem_app g236 (mem_app g237 (mem_app g238 (g239)))))))))))
end BookCrossing.K8.Len.N9
