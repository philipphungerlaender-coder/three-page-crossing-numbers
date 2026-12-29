import BookCrossing.K8.Len.N11.Cert
import BookCrossing.K8.Len.N11.S1
import BookCrossing.K8.Len.N11.S13
import BookCrossing.K8.Len.N11.S14
import BookCrossing.K8.Len.N11.S19
import BookCrossing.K8.Len.N11.S4
namespace BookCrossing.K8.Len.N11
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

def q180 : List RI := [⟨6156, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩]
theorem r180 : E.rootsT (s14.El true) q180 = true := by decide +kernel
theorem g180 : ∀ c, c ∈ q180.map RI.c → FC.Gd E (20, 1, 21438725) 11 100 c := fun c hc => by
  obtain rfl : c = 6156 := by simpa [q180] using hc
  exact FC.gd_root (r := ⟨6156, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r180 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s14.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c14 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z14 hJ
def q181 : List RI := [⟨51, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨52, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨53, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨134, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨215, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨396, [(20, 1, 21438725)], [((20, 1, 25980112), 7)]⟩]
theorem r181 : E.rootsT (s13.El false) q181 = true := by decide +kernel
theorem g181 : ∀ c, c ∈ q181.map RI.c → FC.Gd E (20, 1, 21438725) 11 100 c := FC.gd_set facts geo8 num r181 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c13 false x T hl z13 hT
def q182 : List RI := [⟨397, [(20, 1, 21438725)], [((20, 1, 25980112), 7)]⟩, ⟨398, [(20, 1, 21438725)], [((20, 1, 25980112), 7)]⟩, ⟨1126, [(20, 1, 21438725)], [((20, 1, 25980112), 7)]⟩, ⟨1127, [(20, 1, 21438725)], [((20, 1, 25980112), 7)]⟩, ⟨2960, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨2969, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩]
theorem r182 : E.rootsT (s13.El false) q182 = true := by decide +kernel
theorem g182 : ∀ c, c ∈ q182.map RI.c → FC.Gd E (20, 1, 21438725) 11 100 c := FC.gd_set facts geo8 num r182 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c13 false x T hl z13 hT
def q183 : List RI := [⟨4427, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨5500, [(20, 1, 21438725)], [((20, 1, 25980112), 7)]⟩, ⟨5501, [(20, 1, 21438725)], [((20, 1, 25980112), 7)]⟩]
theorem r183 : E.rootsT (s13.El false) q183 = true := by decide +kernel
theorem g183 : ∀ c, c ∈ q183.map RI.c → FC.Gd E (20, 1, 21438725) 11 100 c := FC.gd_set facts geo8 num r183 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c13 false x T hl z13 hT
def q184 : List RI := [⟨2025, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨2871, [(20, 1, 21438725)], [((20, 1, 25980112), 1)]⟩, ⟨2874, [(20, 1, 21438725)], [((20, 1, 25980112), 1)]⟩, ⟨2876, [(20, 1, 21438725)], [((20, 1, 25980112), 1)]⟩, ⟨4212, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨5058, [(20, 1, 21438725)], [((20, 1, 25980112), 1)]⟩]
theorem r184 : E.rootsT (s13.El true) q184 = true := by decide +kernel
theorem g184 : ∀ c, c ∈ q184.map RI.c → FC.Gd E (20, 1, 21438725) 11 100 c := FC.gd_set facts geo8 num r184 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c13 true x T hl z13 hT
def q185 : List RI := [⟨5061, [(20, 1, 21438725)], [((20, 1, 25980112), 1)]⟩, ⟨5063, [(20, 1, 21438725)], [((20, 1, 25980112), 1)]⟩, ⟨6160, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨6399, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨6401, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨6403, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩]
theorem r185 : E.rootsT (s13.El true) q185 = true := by decide +kernel
theorem g185 : ∀ c, c ∈ q185.map RI.c → FC.Gd E (20, 1, 21438725) 11 100 c := FC.gd_set facts geo8 num r185 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c13 true x T hl z13 hT
def q186 : List RI := [⟨6453, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩]
theorem r186 : E.rootsT (s13.El true) q186 = true := by decide +kernel
theorem g186 : ∀ c, c ∈ q186.map RI.c → FC.Gd E (20, 1, 21438725) 11 100 c := FC.gd_set facts geo8 num r186 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c13 true x T hl z13 hT
def q187 : List RI := [⟨108, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨109, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨3195, [(20, 1, 21438725)], [((20, 1, 25980112), 1)]⟩]
theorem r187 : E.rootsT (s19.El false) q187 = true := by decide +kernel
theorem g187 : ∀ c, c ∈ q187.map RI.c → FC.Gd E (20, 1, 21438725) 11 100 c := FC.gd_set facts geo8 num r187 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c19 false x T hl z19 hT
def q188 : List RI := [⟨337, [(20, 1, 21438725)], [((20, 1, 25980112), 7)]⟩, ⟨2295, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩]
theorem r188 : E.rootsT (s19.El true) q188 = true := by decide +kernel
theorem g188 : ∀ c, c ∈ q188.map RI.c → FC.Gd E (20, 1, 21438725) 11 100 c := FC.gd_set facts geo8 num r188 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c19 true x T hl z19 hT
def q189 : List RI := [⟨122, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩]
theorem r189 : E.rootsT (s1.El false) q189 = true := by decide +kernel
theorem g189 : ∀ c, c ∈ q189.map RI.c → FC.Gd E (20, 1, 21438725) 11 100 c := fun c hc => by
  obtain rfl : c = 122 := by simpa [q189] using hc
  exact FC.gd_root (r := ⟨122, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r189 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s1.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c1 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z1 hJ
def q190 : List RI := [⟨5454, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩]
theorem r190 : E.rootsT (s1.El true) q190 = true := by decide +kernel
theorem g190 : ∀ c, c ∈ q190.map RI.c → FC.Gd E (20, 1, 21438725) 11 100 c := fun c hc => by
  obtain rfl : c = 5454 := by simpa [q190] using hc
  exact FC.gd_root (r := ⟨5454, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r190 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s1.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c1 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z1 hJ
def q191 : List RI := [⟨125, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩]
theorem r191 : E.rootsT (s4.El false) q191 = true := by decide +kernel
theorem g191 : ∀ c, c ∈ q191.map RI.c → FC.Gd E (20, 1, 21438725) 11 100 c := fun c hc => by
  obtain rfl : c = 125 := by simpa [q191] using hc
  exact FC.gd_root (r := ⟨125, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r191 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s4.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c4 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z4 hJ
/-- the page functions of the roots in this file -/
def R15 : List Nat := q180.map RI.c ++ (q181.map RI.c ++ (q182.map RI.c ++ (q183.map RI.c ++ (q184.map RI.c ++ (q185.map RI.c ++ (q186.map RI.c ++ (q187.map RI.c ++ (q188.map RI.c ++ (q189.map RI.c ++ (q190.map RI.c ++ (q191.map RI.c)))))))))))
theorem G15 : ∀ c, c ∈ R15 → FC.Gd E (20, 1, 21438725) 11 100 c := mem_app g180 (mem_app g181 (mem_app g182 (mem_app g183 (mem_app g184 (mem_app g185 (mem_app g186 (mem_app g187 (mem_app g188 (mem_app g189 (mem_app g190 (g191)))))))))))
end BookCrossing.K8.Len.N11
