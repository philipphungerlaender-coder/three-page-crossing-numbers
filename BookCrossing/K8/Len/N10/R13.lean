import BookCrossing.K8.Len.N10.Cert
import BookCrossing.K8.Len.N10.S11
import BookCrossing.K8.Len.N10.S12
import BookCrossing.K8.Len.N10.S14
import BookCrossing.K8.Len.N10.S2
import BookCrossing.K8.Len.N10.S3
import BookCrossing.K8.Len.N10.S4
import BookCrossing.K8.Len.N10.S9
namespace BookCrossing.K8.Len.N10
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

def q156 : List RI := [⟨36, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨37, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨38, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨39, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨42, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨43, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩]
theorem r156 : E.rootsT (s9.El false) q156 = true := by decide +kernel
theorem g156 : ∀ c, c ∈ q156.map RI.c → FC.Gd E (18, 1, 21608641) 10 79 c := FC.gd_set facts geo8 num r156 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c9 false x T hl z9 hT
def q157 : List RI := [⟨324, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨1053, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨1782, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨2511, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨3969, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨4698, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩]
theorem r157 : E.rootsT (s9.El true) q157 = true := by decide +kernel
theorem g157 : ∀ c, c ∈ q157.map RI.c → FC.Gd E (18, 1, 21608641) 10 79 c := FC.gd_set facts geo8 num r157 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c9 true x T hl z9 hT
def q158 : List RI := [⟨40, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩]
theorem r158 : E.rootsT (s2.El false) q158 = true := by decide +kernel
theorem g158 : ∀ c, c ∈ q158.map RI.c → FC.Gd E (18, 1, 21608641) 10 79 c := fun c hc => by
  obtain rfl : c = 40 := by simpa [q158] using hc
  exact FC.gd_root (r := ⟨40, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r158 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s2.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c2 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z2 hJ
def q159 : List RI := [⟨41, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩]
theorem r159 : E.rootsT (s3.El false) q159 = true := by decide +kernel
theorem g159 : ∀ c, c ∈ q159.map RI.c → FC.Gd E (18, 1, 21608641) 10 79 c := fun c hc => by
  obtain rfl : c = 41 := by simpa [q159] using hc
  exact FC.gd_root (r := ⟨41, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r159 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s3.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c3 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z3 hJ
def q160 : List RI := [⟨5427, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩]
theorem r160 : E.rootsT (s3.El true) q160 = true := by decide +kernel
theorem g160 : ∀ c, c ∈ q160.map RI.c → FC.Gd E (18, 1, 21608641) 10 79 c := fun c hc => by
  obtain rfl : c = 5427 := by simpa [q160] using hc
  exact FC.gd_root (r := ⟨5427, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r160 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s3.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c3 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z3 hJ
def q161 : List RI := [⟨44, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩]
theorem r161 : E.rootsT (s12.El false) q161 = true := by decide +kernel
theorem g161 : ∀ c, c ∈ q161.map RI.c → FC.Gd E (18, 1, 21608641) 10 79 c := FC.gd_set facts geo8 num r161 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c12 false x T hl z12 hT
def q162 : List RI := [⟨6156, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩]
theorem r162 : E.rootsT (s12.El true) q162 = true := by decide +kernel
theorem g162 : ∀ c, c ∈ q162.map RI.c → FC.Gd E (18, 1, 21608641) 10 79 c := FC.gd_set facts geo8 num r162 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c12 true x T hl z12 hT
def q163 : List RI := [⟨656, [(18, 1, 21608641)], [((18, 1, 26677905), 4)]⟩, ⟨2133, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨4320, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨6507, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩]
theorem r163 : E.rootsT (s11.El true) q163 = true := by decide +kernel
theorem g163 : ∀ c, c ∈ q163.map RI.c → FC.Gd E (18, 1, 21608641) 10 79 c := FC.gd_set facts geo8 num r163 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c11 true x T hl z11 hT
def q164 : List RI := [⟨134, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨159, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨160, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨161, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩]
theorem r164 : E.rootsT (s11.El false) q164 = true := by decide +kernel
theorem g164 : ∀ c, c ∈ q164.map RI.c → FC.Gd E (18, 1, 21608641) 10 79 c := FC.gd_set facts geo8 num r164 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c11 false x T hl z11 hT
def q165 : List RI := [⟨108, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩]
theorem r165 : E.rootsT (s14.El false) q165 = true := by decide +kernel
theorem g165 : ∀ c, c ∈ q165.map RI.c → FC.Gd E (18, 1, 21608641) 10 79 c := FC.gd_set facts geo8 num r165 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c14 false x T hl z14 hT
def q166 : List RI := [⟨109, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨110, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨116, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨117, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨118, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨119, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩]
theorem r166 : E.rootsT (s4.El false) q166 = true := by decide +kernel
theorem g166 : ∀ c, c ∈ q166.map RI.c → FC.Gd E (18, 1, 21608641) 10 79 c := FC.gd_set facts geo8 num r166 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c4 false x T hl z4 hT
def q167 : List RI := [⟨123, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨124, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨125, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨396, [(18, 1, 21608641)], [((18, 1, 26677905), 7)]⟩, ⟨397, [(18, 1, 21608641)], [((18, 1, 26677905), 7)]⟩, ⟨398, [(18, 1, 21608641)], [((18, 1, 26677905), 7)]⟩]
theorem r167 : E.rootsT (s4.El false) q167 = true := by decide +kernel
theorem g167 : ∀ c, c ∈ q167.map RI.c → FC.Gd E (18, 1, 21608641) 10 79 c := FC.gd_set facts geo8 num r167 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c4 false x T hl z4 hT
/-- the page functions of the roots in this file -/
def R13 : List Nat := q156.map RI.c ++ (q157.map RI.c ++ (q158.map RI.c ++ (q159.map RI.c ++ (q160.map RI.c ++ (q161.map RI.c ++ (q162.map RI.c ++ (q163.map RI.c ++ (q164.map RI.c ++ (q165.map RI.c ++ (q166.map RI.c ++ (q167.map RI.c)))))))))))
theorem G13 : ∀ c, c ∈ R13 → FC.Gd E (18, 1, 21608641) 10 79 c := mem_app g156 (mem_app g157 (mem_app g158 (mem_app g159 (mem_app g160 (mem_app g161 (mem_app g162 (mem_app g163 (mem_app g164 (mem_app g165 (mem_app g166 (g167)))))))))))
end BookCrossing.K8.Len.N10
