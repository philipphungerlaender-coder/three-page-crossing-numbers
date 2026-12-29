import BookCrossing.K8.Len.N13.Cert
import BookCrossing.K8.Len.N13.S11
import BookCrossing.K8.Len.N13.S19
import BookCrossing.K8.Len.N13.S33
import BookCrossing.K8.Len.N13.S34
import BookCrossing.K8.Len.N13.S43
import BookCrossing.K8.Len.N13.S44
import BookCrossing.K8.Len.N13.S7
namespace BookCrossing.K8.Len.N13
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

def q228 : List RI := [⟨812, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r228 : E.rootsT (s44.El false) q228 = true := by decide +kernel
theorem g228 : ∀ c, c ∈ q228.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := fun c hc => by
  obtain rfl : c = 812 := by simpa [q228] using hc
  exact FC.gd_root (r := ⟨812, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r228 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s44.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c44 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z44 hJ
def q229 : List RI := [⟨4404, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r229 : E.rootsT (s44.El true) q229 = true := by decide +kernel
theorem g229 : ∀ c, c ∈ q229.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := fun c hc => by
  obtain rfl : c = 4404 := by simpa [q229] using hc
  exact FC.gd_root (r := ⟨4404, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r229 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s44.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c44 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z44 hJ
def q230 : List RI := [⟨974, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r230 : E.rootsT (s7.El false) q230 = true := by decide +kernel
theorem g230 : ∀ c, c ∈ q230.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := FC.gd_set facts geo8 num r230 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c7 false x T hl z7 hT
def q231 : List RI := [⟨4386, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r231 : E.rootsT (s7.El true) q231 = true := by decide +kernel
theorem g231 : ∀ c, c ∈ q231.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := FC.gd_set facts geo8 num r231 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c7 true x T hl z7 hT
def q232 : List RI := [⟨1013, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r232 : E.rootsT (s43.El false) q232 = true := by decide +kernel
theorem g232 : ∀ c, c ∈ q232.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := fun c hc => by
  obtain rfl : c = 1013 := by simpa [q232] using hc
  exact FC.gd_root (r := ⟨1013, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r232 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s43.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c43 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z43 hJ
def q233 : List RI := [⟨5439, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r233 : E.rootsT (s43.El true) q233 = true := by decide +kernel
theorem g233 : ∀ c, c ∈ q233.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := fun c hc => by
  obtain rfl : c = 5439 := by simpa [q233] using hc
  exact FC.gd_root (r := ⟨5439, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r233 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s43.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c43 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z43 hJ
def q234 : List RI := [⟨1054, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r234 : E.rootsT (s19.El false) q234 = true := by decide +kernel
theorem g234 : ∀ c, c ∈ q234.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := FC.gd_set facts geo8 num r234 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c19 false x T hl z19 hT
def q235 : List RI := [⟨1055, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r235 : E.rootsT (s11.El false) q235 = true := by decide +kernel
theorem g235 : ∀ c, c ∈ q235.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := fun c hc => by
  obtain rfl : c = 1055 := by simpa [q235] using hc
  exact FC.gd_root (r := ⟨1055, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r235 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s11.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_split geo8 refl8 c11 (L' := s11k1) rfl rfl rfl d11_0 false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z11 hJ fun hJ => LocC.root_case geo8 refl8 c11k1 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z11k1 hJ
def q236 : List RI := [⟨4413, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r236 : E.rootsT (s11.El true) q236 = true := by decide +kernel
theorem g236 : ∀ c, c ∈ q236.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := fun c hc => by
  obtain rfl : c = 4413 := by simpa [q236] using hc
  exact FC.gd_root (r := ⟨4413, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r236 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s11.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_split geo8 refl8 c11 (L' := s11k1) rfl rfl rfl d11_0 true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z11 hJ fun hJ => LocC.root_case geo8 refl8 c11k1 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z11k1 hJ
def q237 : List RI := [⟨1058, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r237 : E.rootsT (s34.El false) q237 = true := by decide +kernel
theorem g237 : ∀ c, c ∈ q237.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := FC.gd_set facts geo8 num r237 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c34 false x T hl z34 hT
def q238 : List RI := [⟨5142, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r238 : E.rootsT (s34.El true) q238 = true := by decide +kernel
theorem g238 : ∀ c, c ∈ q238.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := FC.gd_set facts geo8 num r238 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c34 true x T hl z34 hT
def q239 : List RI := [⟨1094, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r239 : E.rootsT (s33.El false) q239 = true := by decide +kernel
theorem g239 : ∀ c, c ∈ q239.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := FC.gd_set facts geo8 num r239 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c33 false x T hl z33 hT
/-- the page functions of the roots in this file -/
def R19 : List Nat := q228.map RI.c ++ (q229.map RI.c ++ (q230.map RI.c ++ (q231.map RI.c ++ (q232.map RI.c ++ (q233.map RI.c ++ (q234.map RI.c ++ (q235.map RI.c ++ (q236.map RI.c ++ (q237.map RI.c ++ (q238.map RI.c ++ (q239.map RI.c)))))))))))
theorem G19 : ∀ c, c ∈ R19 → FC.Gd E (24, 1, 22871629) 13 149 c := mem_app g228 (mem_app g229 (mem_app g230 (mem_app g231 (mem_app g232 (mem_app g233 (mem_app g234 (mem_app g235 (mem_app g236 (mem_app g237 (mem_app g238 (g239)))))))))))
end BookCrossing.K8.Len.N13
