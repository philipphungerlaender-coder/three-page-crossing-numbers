import BookCrossing.K8.Len.N14.Cert
import BookCrossing.K8.Len.N14.S0
import BookCrossing.K8.Len.N14.S11
import BookCrossing.K8.Len.N14.S15
import BookCrossing.K8.Len.N14.S16
import BookCrossing.K8.Len.N14.S21
import BookCrossing.K8.Len.N14.S22
import BookCrossing.K8.Len.N14.S25
import BookCrossing.K8.Len.N14.S26
namespace BookCrossing.K8.Len.N14
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

def q228 : List RI := [⟨3600, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩, ⟨4320, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩, ⟨4342, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩]
theorem r228 : E.rootsT (s11.El true) q228 = true := by decide +kernel
theorem g228 : ∀ c, c ∈ q228.map RI.c → FC.Gd E (26, 1, 94461600) 14 177 c := FC.gd_set facts geo8 num r228 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c11 true x T hl z11 hT
def q229 : List RI := [⟨284, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩]
theorem r229 : E.rootsT (s26.El false) q229 = true := by decide +kernel
theorem g229 : ∀ c, c ∈ q229.map RI.c → FC.Gd E (26, 1, 94461600) 14 177 c := fun c hc => by
  obtain rfl : c = 284 := by simpa [q229] using hc
  exact FC.gd_root (r := ⟨284, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r229 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s26.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c26 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z26 hJ
def q230 : List RI := [⟨5436, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩]
theorem r230 : E.rootsT (s26.El true) q230 = true := by decide +kernel
theorem g230 : ∀ c, c ∈ q230.map RI.c → FC.Gd E (26, 1, 94461600) 14 177 c := fun c hc => by
  obtain rfl : c = 5436 := by simpa [q230] using hc
  exact FC.gd_root (r := ⟨5436, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r230 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s26.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c26 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z26 hJ
def q231 : List RI := [⟨325, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩]
theorem r231 : E.rootsT (s21.El false) q231 = true := by decide +kernel
theorem g231 : ∀ c, c ∈ q231.map RI.c → FC.Gd E (26, 1, 94461600) 14 177 c := FC.gd_set facts geo8 num r231 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c21 false x T hl z21 hT
def q232 : List RI := [⟨2223, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩]
theorem r232 : E.rootsT (s21.El true) q232 = true := by decide +kernel
theorem g232 : ∀ c, c ∈ q232.map RI.c → FC.Gd E (26, 1, 94461600) 14 177 c := FC.gd_set facts geo8 num r232 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c21 true x T hl z21 hT
def q233 : List RI := [⟨326, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩]
theorem r233 : E.rootsT (s22.El false) q233 = true := by decide +kernel
theorem g233 : ∀ c, c ∈ q233.map RI.c → FC.Gd E (26, 1, 94461600) 14 177 c := fun c hc => by
  obtain rfl : c = 326 := by simpa [q233] using hc
  exact FC.gd_root (r := ⟨326, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r233 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s22.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c22 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z22 hJ
def q234 : List RI := [⟨4410, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩]
theorem r234 : E.rootsT (s22.El true) q234 = true := by decide +kernel
theorem g234 : ∀ c, c ∈ q234.map RI.c → FC.Gd E (26, 1, 94461600) 14 177 c := fun c hc => by
  obtain rfl : c = 4410 := by simpa [q234] using hc
  exact FC.gd_root (r := ⟨4410, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r234 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s22.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c22 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z22 hJ
def q235 : List RI := [⟨328, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩]
theorem r235 : E.rootsT (s25.El false) q235 = true := by decide +kernel
theorem g235 : ∀ c, c ∈ q235.map RI.c → FC.Gd E (26, 1, 94461600) 14 177 c := FC.gd_set facts geo8 num r235 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c25 false x T hl z25 hT
def q236 : List RI := [⟨365, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩]
theorem r236 : E.rootsT (s15.El false) q236 = true := by decide +kernel
theorem g236 : ∀ c, c ∈ q236.map RI.c → FC.Gd E (26, 1, 94461600) 14 177 c := FC.gd_set facts geo8 num r236 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c15 false x T hl z15 hT
def q237 : List RI := [⟨5463, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩]
theorem r237 : E.rootsT (s15.El true) q237 = true := by decide +kernel
theorem g237 : ∀ c, c ∈ q237.map RI.c → FC.Gd E (26, 1, 94461600) 14 177 c := FC.gd_set facts geo8 num r237 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c15 true x T hl z15 hT
def q238 : List RI := [⟨368, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩]
theorem r238 : E.rootsT (s0.El false) q238 = true := by decide +kernel
theorem g238 : ∀ c, c ∈ q238.map RI.c → FC.Gd E (26, 1, 94461600) 14 177 c := fun c hc => by
  obtain rfl : c = 368 := by simpa [q238] using hc
  exact FC.gd_root (r := ⟨368, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r238 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s0.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_split geo8 refl8 c0 (L' := s0k1) rfl rfl rfl d0_0 false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z0 hJ fun hJ => LocC.root_case geo8 refl8 c0k1 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z0k1 hJ
def q239 : List RI := [⟨403, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩]
theorem r239 : E.rootsT (s16.El false) q239 = true := by decide +kernel
theorem g239 : ∀ c, c ∈ q239.map RI.c → FC.Gd E (26, 1, 94461600) 14 177 c := FC.gd_set facts geo8 num r239 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c16 false x T hl z16 hT
/-- the page functions of the roots in this file -/
def R19 : List Nat := q228.map RI.c ++ (q229.map RI.c ++ (q230.map RI.c ++ (q231.map RI.c ++ (q232.map RI.c ++ (q233.map RI.c ++ (q234.map RI.c ++ (q235.map RI.c ++ (q236.map RI.c ++ (q237.map RI.c ++ (q238.map RI.c ++ (q239.map RI.c)))))))))))
theorem G19 : ∀ c, c ∈ R19 → FC.Gd E (26, 1, 94461600) 14 177 c := mem_app g228 (mem_app g229 (mem_app g230 (mem_app g231 (mem_app g232 (mem_app g233 (mem_app g234 (mem_app g235 (mem_app g236 (mem_app g237 (mem_app g238 (g239)))))))))))
end BookCrossing.K8.Len.N14
