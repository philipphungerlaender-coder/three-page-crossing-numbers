import BookCrossing.K8.Len.N7.Cert
import BookCrossing.K8.Len.N7.S15
import BookCrossing.K8.Len.N7.S16
import BookCrossing.K8.Len.N7.S25
import BookCrossing.K8.Len.N7.S26
namespace BookCrossing.K8.Len.N7
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

def q156 : List RI := [⟨44, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r156 : E.rootsT (s15.El false) q156 = true := by decide +kernel
theorem g156 : ∀ c, c ∈ q156.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := fun c hc => by
  obtain rfl : c = 44 := by simpa [q156] using hc
  exact FC.gd_root (r := ⟨44, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r156 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s15.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c15 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z15 hJ
def q157 : List RI := [⟨6156, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r157 : E.rootsT (s15.El true) q157 = true := by decide +kernel
theorem g157 : ∀ c, c ∈ q157.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := fun c hc => by
  obtain rfl : c = 6156 := by simpa [q157] using hc
  exact FC.gd_root (r := ⟨6156, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r157 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s15.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c15 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z15 hJ
def q158 : List RI := [⟨82, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨325, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨326, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨2269, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨2270, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨2513, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r158 : E.rootsT (s26.El false) q158 = true := by decide +kernel
theorem g158 : ∀ c, c ∈ q158.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r158 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c26 false x T hl z26 hT
def q159 : List RI := [⟨2214, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨2215, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨2223, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨4402, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨4410, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨4411, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r159 : E.rootsT (s26.El true) q159 = true := by decide +kernel
theorem g159 : ∀ c, c ∈ q159.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r159 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c26 true x T hl z26 hT
def q160 : List RI := [⟨83, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨108, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨109, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨110, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r160 : E.rootsT (s25.El false) q160 = true := by decide +kernel
theorem g160 : ∀ c, c ∈ q160.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r160 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c25 false x T hl z25 hT
def q161 : List RI := [⟨2295, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨4401, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨4482, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r161 : E.rootsT (s25.El true) q161 = true := by decide +kernel
theorem g161 : ∀ c, c ∈ q161.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r161 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c25 true x T hl z25 hT
def q162 : List RI := [⟨157, [(12, 1, 20423523)], [((12, 1, 31125496), 4)]⟩, ⟨1858, [(12, 1, 20423523)], [((12, 1, 31125496), 4)]⟩, ⟨2344, [(12, 1, 20423523)], [((12, 1, 31125496), 4)]⟩, ⟨2547, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨3384, [(12, 1, 20423523)], [((12, 1, 31125496), 3)]⟩, ⟨3385, [(12, 1, 20423523)], [((12, 1, 31125496), 3)]⟩]
theorem r162 : E.rootsT (s16.El true) q162 = true := by decide +kernel
theorem g162 : ∀ c, c ∈ q162.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r162 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c16 true x T hl z16 hT
def q163 : List RI := [⟨3386, [(12, 1, 20423523)], [((12, 1, 31125496), 3)]⟩, ⟨3390, [(12, 1, 20423523)], [((12, 1, 31125496), 3)]⟩, ⟨3391, [(12, 1, 20423523)], [((12, 1, 31125496), 3)]⟩, ⟨3392, [(12, 1, 20423523)], [((12, 1, 31125496), 3)]⟩, ⟨4045, [(12, 1, 20423523)], [((12, 1, 31125496), 4)]⟩, ⟨4288, [(12, 1, 20423523)], [((12, 1, 31125496), 4)]⟩]
theorem r163 : E.rootsT (s16.El true) q163 = true := by decide +kernel
theorem g163 : ∀ c, c ∈ q163.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r163 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c16 true x T hl z16 hT
def q164 : List RI := [⟨4531, [(12, 1, 20423523)], [((12, 1, 31125496), 4)]⟩, ⟨4734, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨4735, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨5571, [(12, 1, 20423523)], [((12, 1, 31125496), 3)]⟩, ⟨5572, [(12, 1, 20423523)], [((12, 1, 31125496), 3)]⟩, ⟨5573, [(12, 1, 20423523)], [((12, 1, 31125496), 3)]⟩]
theorem r164 : E.rootsT (s16.El true) q164 = true := by decide +kernel
theorem g164 : ∀ c, c ∈ q164.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r164 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c16 true x T hl z16 hT
def q165 : List RI := [⟨5574, [(12, 1, 20423523)], [((12, 1, 31125496), 3)]⟩, ⟨6475, [(12, 1, 20423523)], [((12, 1, 31125496), 4)]⟩]
theorem r165 : E.rootsT (s16.El true) q165 = true := by decide +kernel
theorem g165 : ∀ c, c ∈ q165.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r165 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c16 true x T hl z16 hT
def q166 : List RI := [⟨360, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨361, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨362, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨472, [(12, 1, 20423523)], [((12, 1, 31125496), 5)]⟩, ⟨473, [(12, 1, 20423523)], [((12, 1, 31125496), 5)]⟩, ⟨1200, [(12, 1, 20423523)], [((12, 1, 31125496), 5)]⟩]
theorem r166 : E.rootsT (s16.El false) q166 = true := by decide +kernel
theorem g166 : ∀ c, c ∈ q166.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r166 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c16 false x T hl z16 hT
def q167 : List RI := [⟨1202, [(12, 1, 20423523)], [((12, 1, 31125496), 5)]⟩, ⟨1930, [(12, 1, 20423523)], [((12, 1, 31125496), 5)]⟩, ⟨2549, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨2659, [(12, 1, 20423523)], [((12, 1, 31125496), 5)]⟩, ⟨2660, [(12, 1, 20423523)], [((12, 1, 31125496), 5)]⟩, ⟨3591, [(12, 1, 20423523)], [((12, 1, 31125496), 4)]⟩]
theorem r167 : E.rootsT (s16.El false) q167 = true := by decide +kernel
theorem g167 : ∀ c, c ∈ q167.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r167 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c16 false x T hl z16 hT
/-- the page functions of the roots in this file -/
def R13 : List Nat := q156.map RI.c ++ (q157.map RI.c ++ (q158.map RI.c ++ (q159.map RI.c ++ (q160.map RI.c ++ (q161.map RI.c ++ (q162.map RI.c ++ (q163.map RI.c ++ (q164.map RI.c ++ (q165.map RI.c ++ (q166.map RI.c ++ (q167.map RI.c)))))))))))
theorem G13 : ∀ c, c ∈ R13 → FC.Gd E (12, 1, 20423523) 7 31 c := mem_app g156 (mem_app g157 (mem_app g158 (mem_app g159 (mem_app g160 (mem_app g161 (mem_app g162 (mem_app g163 (mem_app g164 (mem_app g165 (mem_app g166 (g167)))))))))))
end BookCrossing.K8.Len.N7
