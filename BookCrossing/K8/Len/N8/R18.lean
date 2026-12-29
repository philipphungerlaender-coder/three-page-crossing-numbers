import BookCrossing.K8.Len.N8.Cert
import BookCrossing.K8.Len.N8.S11
import BookCrossing.K8.Len.N8.S20
import BookCrossing.K8.Len.N8.S25
import BookCrossing.K8.Len.N8.S34
import BookCrossing.K8.Len.N8.S41
import BookCrossing.K8.Len.N8.S42
import BookCrossing.K8.Len.N8.S45
namespace BookCrossing.K8.Len.N8
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

def q216 : List RI := [⟨4329, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩]
theorem r216 : E.rootsT (s20.El true) q216 = true := by decide +kernel
theorem g216 : ∀ c, c ∈ q216.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := fun c hc => by
  obtain rfl : c = 4329 := by simpa [q216] using hc
  exact FC.gd_root (r := ⟨4329, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r216 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s20.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c20 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z20 hJ
def q217 : List RI := [⟨1821, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨4008, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩]
theorem r217 : E.rootsT (s25.El true) q217 = true := by decide +kernel
theorem g217 : ∀ c, c ∈ q217.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := FC.gd_set facts geo8 num r217 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c25 true x T hl z25 hT
def q218 : List RI := [⟨1095, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨1096, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩]
theorem r218 : E.rootsT (s25.El false) q218 = true := by decide +kernel
theorem g218 : ∀ c, c ∈ q218.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := FC.gd_set facts geo8 num r218 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c25 false x T hl z25 hT
def q219 : List RI := [⟨770, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩]
theorem r219 : E.rootsT (s34.El false) q219 = true := by decide +kernel
theorem g219 : ∀ c, c ∈ q219.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := fun c hc => by
  obtain rfl : c = 770 := by simpa [q219] using hc
  exact FC.gd_root (r := ⟨770, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r219 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s34.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c34 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z34 hJ
def q220 : List RI := [⟨5430, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩]
theorem r220 : E.rootsT (s34.El true) q220 = true := by decide +kernel
theorem g220 : ∀ c, c ∈ q220.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := fun c hc => by
  obtain rfl : c = 5430 := by simpa [q220] using hc
  exact FC.gd_root (r := ⟨5430, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r220 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s34.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c34 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z34 hJ
def q221 : List RI := [⟨812, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩]
theorem r221 : E.rootsT (s41.El false) q221 = true := by decide +kernel
theorem g221 : ∀ c, c ∈ q221.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := fun c hc => by
  obtain rfl : c = 812 := by simpa [q221] using hc
  exact FC.gd_root (r := ⟨812, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r221 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s41.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c41 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z41 hJ
def q222 : List RI := [⟨4404, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩]
theorem r222 : E.rootsT (s41.El true) q222 = true := by decide +kernel
theorem g222 : ∀ c, c ∈ q222.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := fun c hc => by
  obtain rfl : c = 4404 := by simpa [q222] using hc
  exact FC.gd_root (r := ⟨4404, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r222 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s41.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c41 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z41 hJ
def q223 : List RI := [⟨1013, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩]
theorem r223 : E.rootsT (s42.El false) q223 = true := by decide +kernel
theorem g223 : ∀ c, c ∈ q223.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := fun c hc => by
  obtain rfl : c = 1013 := by simpa [q223] using hc
  exact FC.gd_root (r := ⟨1013, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r223 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s42.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c42 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z42 hJ
def q224 : List RI := [⟨5439, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩]
theorem r224 : E.rootsT (s42.El true) q224 = true := by decide +kernel
theorem g224 : ∀ c, c ∈ q224.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := fun c hc => by
  obtain rfl : c = 5439 := by simpa [q224] using hc
  exact FC.gd_root (r := ⟨5439, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r224 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s42.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c42 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z42 hJ
def q225 : List RI := [⟨1055, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩]
theorem r225 : E.rootsT (s11.El false) q225 = true := by decide +kernel
theorem g225 : ∀ c, c ∈ q225.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := fun c hc => by
  obtain rfl : c = 1055 := by simpa [q225] using hc
  exact FC.gd_root (r := ⟨1055, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r225 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s11.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c11 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z11 hJ
def q226 : List RI := [⟨4413, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩]
theorem r226 : E.rootsT (s11.El true) q226 = true := by decide +kernel
theorem g226 : ∀ c, c ∈ q226.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := fun c hc => by
  obtain rfl : c = 4413 := by simpa [q226] using hc
  exact FC.gd_root (r := ⟨4413, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r226 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s11.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c11 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z11 hJ
def q227 : List RI := [⟨1119, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩]
theorem r227 : E.rootsT (s45.El false) q227 = true := by decide +kernel
theorem g227 : ∀ c, c ∈ q227.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := fun c hc => by
  obtain rfl : c = 1119 := by simpa [q227] using hc
  exact FC.gd_root (r := ⟨1119, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r227 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s45.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c45 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z45 hJ
/-- the page functions of the roots in this file -/
def R18 : List Nat := q216.map RI.c ++ (q217.map RI.c ++ (q218.map RI.c ++ (q219.map RI.c ++ (q220.map RI.c ++ (q221.map RI.c ++ (q222.map RI.c ++ (q223.map RI.c ++ (q224.map RI.c ++ (q225.map RI.c ++ (q226.map RI.c ++ (q227.map RI.c)))))))))))
theorem G18 : ∀ c, c ∈ R18 → FC.Gd E (14, 1, 20637447) 8 45 c := mem_app g216 (mem_app g217 (mem_app g218 (mem_app g219 (mem_app g220 (mem_app g221 (mem_app g222 (mem_app g223 (mem_app g224 (mem_app g225 (mem_app g226 (g227)))))))))))
end BookCrossing.K8.Len.N8
