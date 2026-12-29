import BookCrossing.K8.Len.N9.Cert
import BookCrossing.K8.Len.N9.S1
import BookCrossing.K8.Len.N9.S14
import BookCrossing.K8.Len.N9.S27
import BookCrossing.K8.Len.N9.S3
import BookCrossing.K8.Len.N9.S31
import BookCrossing.K8.Len.N9.S34
import BookCrossing.K8.Len.N9.S8
namespace BookCrossing.K8.Len.N9
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

def q156 : List RI := [⟨36, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨37, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨38, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r156 : E.rootsT (s27.El false) q156 = true := by decide +kernel
theorem g156 : ∀ c, c ∈ q156.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := FC.gd_set facts geo8 num r156 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c27 false x T hl z27 hT
def q157 : List RI := [⟨324, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨2511, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨4698, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r157 : E.rootsT (s27.El true) q157 = true := by decide +kernel
theorem g157 : ∀ c, c ∈ q157.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := FC.gd_set facts geo8 num r157 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c27 true x T hl z27 hT
def q158 : List RI := [⟨39, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r158 : E.rootsT (s8.El false) q158 = true := by decide +kernel
theorem g158 : ∀ c, c ∈ q158.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := fun c hc => by
  obtain rfl : c = 39 := by simpa [q158] using hc
  exact FC.gd_root (r := ⟨39, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r158 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s8.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c8 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z8 hJ
def q159 : List RI := [⟨1053, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r159 : E.rootsT (s8.El true) q159 = true := by decide +kernel
theorem g159 : ∀ c, c ∈ q159.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := fun c hc => by
  obtain rfl : c = 1053 := by simpa [q159] using hc
  exact FC.gd_root (r := ⟨1053, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r159 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s8.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c8 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z8 hJ
def q160 : List RI := [⟨40, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r160 : E.rootsT (s1.El false) q160 = true := by decide +kernel
theorem g160 : ∀ c, c ∈ q160.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := fun c hc => by
  obtain rfl : c = 40 := by simpa [q160] using hc
  exact FC.gd_root (r := ⟨40, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r160 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s1.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c1 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z1 hJ
def q161 : List RI := [⟨41, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r161 : E.rootsT (s3.El false) q161 = true := by decide +kernel
theorem g161 : ∀ c, c ∈ q161.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := fun c hc => by
  obtain rfl : c = 41 := by simpa [q161] using hc
  exact FC.gd_root (r := ⟨41, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r161 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s3.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c3 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z3 hJ
def q162 : List RI := [⟨5427, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r162 : E.rootsT (s3.El true) q162 = true := by decide +kernel
theorem g162 : ∀ c, c ∈ q162.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := fun c hc => by
  obtain rfl : c = 5427 := by simpa [q162] using hc
  exact FC.gd_root (r := ⟨5427, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r162 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s3.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c3 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z3 hJ
def q163 : List RI := [⟨42, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨773, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨2960, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨5147, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r163 : E.rootsT (s34.El false) q163 = true := by decide +kernel
theorem g163 : ∀ c, c ∈ q163.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := FC.gd_set facts geo8 num r163 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c34 false x T hl z34 hT
def q164 : List RI := [⟨1782, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨6159, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨6160, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨6161, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r164 : E.rootsT (s34.El true) q164 = true := by decide +kernel
theorem g164 : ∀ c, c ∈ q164.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := FC.gd_set facts geo8 num r164 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c34 true x T hl z34 hT
def q165 : List RI := [⟨4296, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨6483, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r165 : E.rootsT (s31.El true) q165 = true := by decide +kernel
theorem g165 : ∀ c, c ∈ q165.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := FC.gd_set facts geo8 num r165 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c31 true x T hl z31 hT
def q166 : List RI := [⟨808, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨809, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r166 : E.rootsT (s31.El false) q166 = true := by decide +kernel
theorem g166 : ∀ c, c ∈ q166.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := FC.gd_set facts geo8 num r166 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c31 false x T hl z31 hT
def q167 : List RI := [⟨44, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r167 : E.rootsT (s14.El false) q167 = true := by decide +kernel
theorem g167 : ∀ c, c ∈ q167.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := fun c hc => by
  obtain rfl : c = 44 := by simpa [q167] using hc
  exact FC.gd_root (r := ⟨44, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r167 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s14.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c14 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z14 hJ
/-- the page functions of the roots in this file -/
def R13 : List Nat := q156.map RI.c ++ (q157.map RI.c ++ (q158.map RI.c ++ (q159.map RI.c ++ (q160.map RI.c ++ (q161.map RI.c ++ (q162.map RI.c ++ (q163.map RI.c ++ (q164.map RI.c ++ (q165.map RI.c ++ (q166.map RI.c ++ (q167.map RI.c)))))))))))
theorem G13 : ∀ c, c ∈ R13 → FC.Gd E (16, 1, 21157684) 9 61 c := mem_app g156 (mem_app g157 (mem_app g158 (mem_app g159 (mem_app g160 (mem_app g161 (mem_app g162 (mem_app g163 (mem_app g164 (mem_app g165 (mem_app g166 (g167)))))))))))
end BookCrossing.K8.Len.N9
