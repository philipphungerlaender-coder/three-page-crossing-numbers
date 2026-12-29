import BookCrossing.K8.Len.N13.Cert
import BookCrossing.K8.Len.N13.S16
import BookCrossing.K8.Len.N13.S17
import BookCrossing.K8.Len.N13.S2
import BookCrossing.K8.Len.N13.S28
import BookCrossing.K8.Len.N13.S3
import BookCrossing.K8.Len.N13.S9
namespace BookCrossing.K8.Len.N13
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

def q168 : List RI := [⟨2511, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨4698, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r168 : E.rootsT (s28.El true) q168 = true := by decide +kernel
theorem g168 : ∀ c, c ∈ q168.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := FC.gd_set facts geo8 num r168 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c28 true x T hl z28 hT
def q169 : List RI := [⟨39, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r169 : E.rootsT (s9.El false) q169 = true := by decide +kernel
theorem g169 : ∀ c, c ∈ q169.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := fun c hc => by
  obtain rfl : c = 39 := by simpa [q169] using hc
  exact FC.gd_root (r := ⟨39, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r169 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s9.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_split geo8 refl8 c9 (L' := s9k1) rfl rfl rfl d9_0 false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z9 hJ fun hJ => LocC.root_case geo8 refl8 c9k1 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z9k1 hJ
def q170 : List RI := [⟨1053, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r170 : E.rootsT (s9.El true) q170 = true := by decide +kernel
theorem g170 : ∀ c, c ∈ q170.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := fun c hc => by
  obtain rfl : c = 1053 := by simpa [q170] using hc
  exact FC.gd_root (r := ⟨1053, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r170 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s9.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_split geo8 refl8 c9 (L' := s9k1) rfl rfl rfl d9_0 true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z9 hJ fun hJ => LocC.root_case geo8 refl8 c9k1 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z9k1 hJ
def q171 : List RI := [⟨40, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r171 : E.rootsT (s2.El false) q171 = true := by decide +kernel
theorem g171 : ∀ c, c ∈ q171.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := fun c hc => by
  obtain rfl : c = 40 := by simpa [q171] using hc
  exact FC.gd_root (r := ⟨40, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r171 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s2.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_split geo8 refl8 c2 (L' := s2k1) rfl rfl rfl d2_0 false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z2 hJ fun hJ => LocC.root_case geo8 refl8 c2k1 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z2k1 hJ
def q172 : List RI := [⟨41, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r172 : E.rootsT (s3.El false) q172 = true := by decide +kernel
theorem g172 : ∀ c, c ∈ q172.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := fun c hc => by
  obtain rfl : c = 41 := by simpa [q172] using hc
  exact FC.gd_root (r := ⟨41, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r172 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s3.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_split geo8 refl8 c3 (L' := s3k1) rfl rfl rfl d3_0 false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z3 hJ fun hJ => LocC.root_case geo8 refl8 c3k1 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z3k1 hJ
def q173 : List RI := [⟨5427, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r173 : E.rootsT (s3.El true) q173 = true := by decide +kernel
theorem g173 : ∀ c, c ∈ q173.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := fun c hc => by
  obtain rfl : c = 5427 := by simpa [q173] using hc
  exact FC.gd_root (r := ⟨5427, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r173 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s3.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_split geo8 refl8 c3 (L' := s3k1) rfl rfl rfl d3_0 true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z3 hJ fun hJ => LocC.root_case geo8 refl8 c3k1 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z3k1 hJ
def q174 : List RI := [⟨2142, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨2143, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨2144, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨3600, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨4329, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨4330, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r174 : E.rootsT (s17.El true) q174 = true := by decide +kernel
theorem g174 : ∀ c, c ∈ q174.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := FC.gd_set facts geo8 num r174 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c17 true x T hl z17 hT
def q175 : List RI := [⟨4331, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨6517, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨6518, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r175 : E.rootsT (s17.El true) q175 = true := by decide +kernel
theorem g175 : ∀ c, c ∈ q175.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := FC.gd_set facts geo8 num r175 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c17 true x T hl z17 hT
def q176 : List RI := [⟨396, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨400, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨402, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨403, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨2589, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨2590, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r176 : E.rootsT (s17.El false) q176 = true := by decide +kernel
theorem g176 : ∀ c, c ∈ q176.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := FC.gd_set facts geo8 num r176 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c17 false x T hl z17 hT
def q177 : List RI := [⟨2591, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨4776, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨4777, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨4778, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r177 : E.rootsT (s17.El false) q177 = true := by decide +kernel
theorem g177 : ∀ c, c ∈ q177.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := FC.gd_set facts geo8 num r177 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c17 false x T hl z17 hT
def q178 : List RI := [⟨44, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r178 : E.rootsT (s16.El false) q178 = true := by decide +kernel
theorem g178 : ∀ c, c ∈ q178.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := fun c hc => by
  obtain rfl : c = 44 := by simpa [q178] using hc
  exact FC.gd_root (r := ⟨44, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r178 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s16.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c16 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z16 hJ
def q179 : List RI := [⟨6156, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r179 : E.rootsT (s16.El true) q179 = true := by decide +kernel
theorem g179 : ∀ c, c ∈ q179.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := fun c hc => by
  obtain rfl : c = 6156 := by simpa [q179] using hc
  exact FC.gd_root (r := ⟨6156, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r179 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s16.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c16 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z16 hJ
/-- the page functions of the roots in this file -/
def R14 : List Nat := q168.map RI.c ++ (q169.map RI.c ++ (q170.map RI.c ++ (q171.map RI.c ++ (q172.map RI.c ++ (q173.map RI.c ++ (q174.map RI.c ++ (q175.map RI.c ++ (q176.map RI.c ++ (q177.map RI.c ++ (q178.map RI.c ++ (q179.map RI.c)))))))))))
theorem G14 : ∀ c, c ∈ R14 → FC.Gd E (24, 1, 22871629) 13 149 c := mem_app g168 (mem_app g169 (mem_app g170 (mem_app g171 (mem_app g172 (mem_app g173 (mem_app g174 (mem_app g175 (mem_app g176 (mem_app g177 (mem_app g178 (g179)))))))))))
end BookCrossing.K8.Len.N13
