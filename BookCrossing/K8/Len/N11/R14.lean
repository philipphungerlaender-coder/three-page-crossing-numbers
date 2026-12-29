import BookCrossing.K8.Len.N11.Cert
import BookCrossing.K8.Len.N11.S14
import BookCrossing.K8.Len.N11.S18
import BookCrossing.K8.Len.N11.S2
import BookCrossing.K8.Len.N11.S21
import BookCrossing.K8.Len.N11.S23
import BookCrossing.K8.Len.N11.S3
import BookCrossing.K8.Len.N11.S9
namespace BookCrossing.K8.Len.N11
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

def q168 : List RI := [⟨31, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩]
theorem r168 : E.rootsT (s23.El false) q168 = true := by decide +kernel
theorem g168 : ∀ c, c ∈ q168.map RI.c → FC.Gd E (20, 1, 21438725) 11 100 c := FC.gd_set facts geo8 num r168 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c23 false x T hl z23 hT
def q169 : List RI := [⟨2997, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩]
theorem r169 : E.rootsT (s23.El true) q169 = true := by decide +kernel
theorem g169 : ∀ c, c ∈ q169.map RI.c → FC.Gd E (20, 1, 21438725) 11 100 c := FC.gd_set facts geo8 num r169 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c23 true x T hl z23 hT
def q170 : List RI := [⟨36, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨37, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨38, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩]
theorem r170 : E.rootsT (s21.El false) q170 = true := by decide +kernel
theorem g170 : ∀ c, c ∈ q170.map RI.c → FC.Gd E (20, 1, 21438725) 11 100 c := FC.gd_set facts geo8 num r170 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c21 false x T hl z21 hT
def q171 : List RI := [⟨324, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨328, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨2511, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨4698, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩]
theorem r171 : E.rootsT (s21.El true) q171 = true := by decide +kernel
theorem g171 : ∀ c, c ∈ q171.map RI.c → FC.Gd E (20, 1, 21438725) 11 100 c := FC.gd_set facts geo8 num r171 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c21 true x T hl z21 hT
def q172 : List RI := [⟨39, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩]
theorem r172 : E.rootsT (s9.El false) q172 = true := by decide +kernel
theorem g172 : ∀ c, c ∈ q172.map RI.c → FC.Gd E (20, 1, 21438725) 11 100 c := fun c hc => by
  obtain rfl : c = 39 := by simpa [q172] using hc
  exact FC.gd_root (r := ⟨39, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r172 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s9.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c9 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z9 hJ
def q173 : List RI := [⟨1053, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩]
theorem r173 : E.rootsT (s9.El true) q173 = true := by decide +kernel
theorem g173 : ∀ c, c ∈ q173.map RI.c → FC.Gd E (20, 1, 21438725) 11 100 c := fun c hc => by
  obtain rfl : c = 1053 := by simpa [q173] using hc
  exact FC.gd_root (r := ⟨1053, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r173 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s9.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c9 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z9 hJ
def q174 : List RI := [⟨40, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩]
theorem r174 : E.rootsT (s2.El false) q174 = true := by decide +kernel
theorem g174 : ∀ c, c ∈ q174.map RI.c → FC.Gd E (20, 1, 21438725) 11 100 c := fun c hc => by
  obtain rfl : c = 40 := by simpa [q174] using hc
  exact FC.gd_root (r := ⟨40, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r174 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s2.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c2 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z2 hJ
def q175 : List RI := [⟨41, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩]
theorem r175 : E.rootsT (s3.El false) q175 = true := by decide +kernel
theorem g175 : ∀ c, c ∈ q175.map RI.c → FC.Gd E (20, 1, 21438725) 11 100 c := fun c hc => by
  obtain rfl : c = 41 := by simpa [q175] using hc
  exact FC.gd_root (r := ⟨41, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r175 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s3.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c3 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z3 hJ
def q176 : List RI := [⟨5427, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩]
theorem r176 : E.rootsT (s3.El true) q176 = true := by decide +kernel
theorem g176 : ∀ c, c ∈ q176.map RI.c → FC.Gd E (20, 1, 21438725) 11 100 c := fun c hc => by
  obtain rfl : c = 5427 := by simpa [q176] using hc
  exact FC.gd_root (r := ⟨5427, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r176 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s3.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c3 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z3 hJ
def q177 : List RI := [⟨2142, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨4329, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨6517, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨6518, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩]
theorem r177 : E.rootsT (s18.El true) q177 = true := by decide +kernel
theorem g177 : ∀ c, c ∈ q177.map RI.c → FC.Gd E (20, 1, 21438725) 11 100 c := FC.gd_set facts geo8 num r177 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c18 true x T hl z18 hT
def q178 : List RI := [⟨402, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨403, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨2591, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨4778, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩]
theorem r178 : E.rootsT (s18.El false) q178 = true := by decide +kernel
theorem g178 : ∀ c, c ∈ q178.map RI.c → FC.Gd E (20, 1, 21438725) 11 100 c := FC.gd_set facts geo8 num r178 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c18 false x T hl z18 hT
def q179 : List RI := [⟨44, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩]
theorem r179 : E.rootsT (s14.El false) q179 = true := by decide +kernel
theorem g179 : ∀ c, c ∈ q179.map RI.c → FC.Gd E (20, 1, 21438725) 11 100 c := fun c hc => by
  obtain rfl : c = 44 := by simpa [q179] using hc
  exact FC.gd_root (r := ⟨44, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r179 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s14.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c14 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z14 hJ
/-- the page functions of the roots in this file -/
def R14 : List Nat := q168.map RI.c ++ (q169.map RI.c ++ (q170.map RI.c ++ (q171.map RI.c ++ (q172.map RI.c ++ (q173.map RI.c ++ (q174.map RI.c ++ (q175.map RI.c ++ (q176.map RI.c ++ (q177.map RI.c ++ (q178.map RI.c ++ (q179.map RI.c)))))))))))
theorem G14 : ∀ c, c ∈ R14 → FC.Gd E (20, 1, 21438725) 11 100 c := mem_app g168 (mem_app g169 (mem_app g170 (mem_app g171 (mem_app g172 (mem_app g173 (mem_app g174 (mem_app g175 (mem_app g176 (mem_app g177 (mem_app g178 (g179)))))))))))
end BookCrossing.K8.Len.N11
