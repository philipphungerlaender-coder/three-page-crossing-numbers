import BookCrossing.K8.Len.N8.Cert
import BookCrossing.K8.Len.N8.S23
import BookCrossing.K8.Len.N8.S24
import BookCrossing.K8.Len.N8.S26
import BookCrossing.K8.Len.N8.S35
import BookCrossing.K8.Len.N8.S44
namespace BookCrossing.K8.Len.N8
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

def q168 : List RI := [⟨2025, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨2026, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨2027, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨4212, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨4213, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨4214, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩]
theorem r168 : E.rootsT (s24.El true) q168 = true := by decide +kernel
theorem g168 : ∀ c, c ∈ q168.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := FC.gd_set facts geo8 num r168 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c24 true x T hl z24 hT
def q169 : List RI := [⟨6399, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨6400, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨6401, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨6453, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨6454, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨6455, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩]
theorem r169 : E.rootsT (s24.El true) q169 = true := by decide +kernel
theorem g169 : ∀ c, c ∈ q169.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := FC.gd_set facts geo8 num r169 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c24 true x T hl z24 hT
def q170 : List RI := [⟨83, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩]
theorem r170 : E.rootsT (s44.El false) q170 = true := by decide +kernel
theorem g170 : ∀ c, c ∈ q170.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := fun c hc => by
  obtain rfl : c = 83 := by simpa [q170] using hc
  exact FC.gd_root (r := ⟨83, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r170 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s44.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c44 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z44 hJ
def q171 : List RI := [⟨4401, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩]
theorem r171 : E.rootsT (s44.El true) q171 = true := by decide +kernel
theorem g171 : ∀ c, c ∈ q171.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := fun c hc => by
  obtain rfl : c = 4401 := by simpa [q171] using hc
  exact FC.gd_root (r := ⟨4401, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r171 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s44.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c44 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z44 hJ
def q172 : List RI := [⟨94, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨95, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩]
theorem r172 : E.rootsT (s35.El false) q172 = true := by decide +kernel
theorem g172 : ∀ c, c ∈ q172.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := FC.gd_set facts geo8 num r172 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c35 false x T hl z35 hT
def q173 : List RI := [⟨5373, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩]
theorem r173 : E.rootsT (s35.El true) q173 = true := by decide +kernel
theorem g173 : ∀ c, c ∈ q173.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := FC.gd_set facts geo8 num r173 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c35 true x T hl z35 hT
def q174 : List RI := [⟨108, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨109, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨110, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨2296, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨2297, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨4484, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩]
theorem r174 : E.rootsT (s26.El false) q174 = true := by decide +kernel
theorem g174 : ∀ c, c ∈ q174.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := FC.gd_set facts geo8 num r174 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c26 false x T hl z26 hT
def q175 : List RI := [⟨2295, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨4482, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨4483, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩]
theorem r175 : E.rootsT (s26.El true) q175 = true := by decide +kernel
theorem g175 : ∀ c, c ∈ q175.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := FC.gd_set facts geo8 num r175 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c26 true x T hl z26 hT
def q176 : List RI := [⟨111, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨112, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨113, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨123, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨124, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨129, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩]
theorem r176 : E.rootsT (s23.El false) q176 = true := by decide +kernel
theorem g176 : ∀ c, c ∈ q176.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := FC.gd_set facts geo8 num r176 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c23 false x T hl z23 hT
def q177 : List RI := [⟨130, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨131, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨132, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨133, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨2319, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨2320, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩]
theorem r177 : E.rootsT (s23.El false) q177 = true := by decide +kernel
theorem g177 : ∀ c, c ∈ q177.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := FC.gd_set facts geo8 num r177 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c23 false x T hl z23 hT
def q178 : List RI := [⟨837, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨1323, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨1809, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨2052, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨2053, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨2054, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩]
theorem r178 : E.rootsT (s23.El true) q178 = true := by decide +kernel
theorem g178 : ∀ c, c ∈ q178.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := FC.gd_set facts geo8 num r178 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c23 true x T hl z23 hT
def q179 : List RI := [⟨3024, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨3510, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨3996, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨4239, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨5211, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨5697, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩]
theorem r179 : E.rootsT (s23.El true) q179 = true := by decide +kernel
theorem g179 : ∀ c, c ∈ q179.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := FC.gd_set facts geo8 num r179 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c23 true x T hl z23 hT
/-- the page functions of the roots in this file -/
def R14 : List Nat := q168.map RI.c ++ (q169.map RI.c ++ (q170.map RI.c ++ (q171.map RI.c ++ (q172.map RI.c ++ (q173.map RI.c ++ (q174.map RI.c ++ (q175.map RI.c ++ (q176.map RI.c ++ (q177.map RI.c ++ (q178.map RI.c ++ (q179.map RI.c)))))))))))
theorem G14 : ∀ c, c ∈ R14 → FC.Gd E (14, 1, 20637447) 8 45 c := mem_app g168 (mem_app g169 (mem_app g170 (mem_app g171 (mem_app g172 (mem_app g173 (mem_app g174 (mem_app g175 (mem_app g176 (mem_app g177 (mem_app g178 (g179)))))))))))
end BookCrossing.K8.Len.N8
