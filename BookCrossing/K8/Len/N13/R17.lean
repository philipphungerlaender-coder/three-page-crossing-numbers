import BookCrossing.K8.Len.N13.Cert
import BookCrossing.K8.Len.N13.S0
import BookCrossing.K8.Len.N13.S15
import BookCrossing.K8.Len.N13.S25
import BookCrossing.K8.Len.N13.S26
import BookCrossing.K8.Len.N13.S30
import BookCrossing.K8.Len.N13.S31
import BookCrossing.K8.Len.N13.S32
import BookCrossing.K8.Len.N13.S38
namespace BookCrossing.K8.Len.N13
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

def q204 : List RI := [⟨4410, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r204 : E.rootsT (s30.El true) q204 = true := by decide +kernel
theorem g204 : ∀ c, c ∈ q204.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := fun c hc => by
  obtain rfl : c = 4410 := by simpa [q204] using hc
  exact FC.gd_root (r := ⟨4410, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r204 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s30.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c30 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z30 hJ
def q205 : List RI := [⟨328, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r205 : E.rootsT (s38.El false) q205 = true := by decide +kernel
theorem g205 : ∀ c, c ∈ q205.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := FC.gd_set facts geo8 num r205 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c38 false x T hl z38 hT
def q206 : List RI := [⟨359, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r206 : E.rootsT (s32.El false) q206 = true := by decide +kernel
theorem g206 : ∀ c, c ∈ q206.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := FC.gd_set facts geo8 num r206 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c32 false x T hl z32 hT
def q207 : List RI := [⟨5949, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r207 : E.rootsT (s32.El true) q207 = true := by decide +kernel
theorem g207 : ∀ c, c ∈ q207.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := FC.gd_set facts geo8 num r207 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c32 true x T hl z32 hT
def q208 : List RI := [⟨360, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r208 : E.rootsT (s25.El false) q208 = true := by decide +kernel
theorem g208 : ∀ c, c ∈ q208.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := FC.gd_set facts geo8 num r208 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c25 false x T hl z25 hT
def q209 : List RI := [⟨362, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r209 : E.rootsT (s31.El false) q209 = true := by decide +kernel
theorem g209 : ∀ c, c ∈ q209.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := FC.gd_set facts geo8 num r209 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c31 false x T hl z31 hT
def q210 : List RI := [⟨4734, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r210 : E.rootsT (s31.El true) q210 = true := by decide +kernel
theorem g210 : ∀ c, c ∈ q210.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := FC.gd_set facts geo8 num r210 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c31 true x T hl z31 hT
def q211 : List RI := [⟨363, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨365, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r211 : E.rootsT (s15.El false) q211 = true := by decide +kernel
theorem g211 : ∀ c, c ∈ q211.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := FC.gd_set facts geo8 num r211 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c15 false x T hl z15 hT
def q212 : List RI := [⟨1089, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨5463, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r212 : E.rootsT (s15.El true) q212 = true := by decide +kernel
theorem g212 : ∀ c, c ∈ q212.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := FC.gd_set facts geo8 num r212 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c15 true x T hl z15 hT
def q213 : List RI := [⟨366, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨367, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r213 : E.rootsT (s26.El false) q213 = true := by decide +kernel
theorem g213 : ∀ c, c ∈ q213.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := FC.gd_set facts geo8 num r213 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c26 false x T hl z26 hT
def q214 : List RI := [⟨1818, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨4005, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r214 : E.rootsT (s26.El true) q214 = true := by decide +kernel
theorem g214 : ∀ c, c ∈ q214.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := FC.gd_set facts geo8 num r214 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c26 true x T hl z26 hT
def q215 : List RI := [⟨368, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r215 : E.rootsT (s0.El false) q215 = true := by decide +kernel
theorem g215 : ∀ c, c ∈ q215.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := fun c hc => by
  obtain rfl : c = 368 := by simpa [q215] using hc
  exact FC.gd_root (r := ⟨368, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r215 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s0.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_split geo8 refl8 c0 (L' := s0k1) rfl rfl rfl d0_0 false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z0 hJ fun hJ => LocC.root_case geo8 refl8 c0k1 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z0k1 hJ
/-- the page functions of the roots in this file -/
def R17 : List Nat := q204.map RI.c ++ (q205.map RI.c ++ (q206.map RI.c ++ (q207.map RI.c ++ (q208.map RI.c ++ (q209.map RI.c ++ (q210.map RI.c ++ (q211.map RI.c ++ (q212.map RI.c ++ (q213.map RI.c ++ (q214.map RI.c ++ (q215.map RI.c)))))))))))
theorem G17 : ∀ c, c ∈ R17 → FC.Gd E (24, 1, 22871629) 13 149 c := mem_app g204 (mem_app g205 (mem_app g206 (mem_app g207 (mem_app g208 (mem_app g209 (mem_app g210 (mem_app g211 (mem_app g212 (mem_app g213 (mem_app g214 (g215)))))))))))
end BookCrossing.K8.Len.N13
