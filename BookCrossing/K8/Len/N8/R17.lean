import BookCrossing.K8.Len.N8.Cert
import BookCrossing.K8.Len.N8.S1
import BookCrossing.K8.Len.N8.S20
import BookCrossing.K8.Len.N8.S28
import BookCrossing.K8.Len.N8.S32
import BookCrossing.K8.Len.N8.S33
import BookCrossing.K8.Len.N8.S36
import BookCrossing.K8.Len.N8.S40
import BookCrossing.K8.Len.N8.S7
namespace BookCrossing.K8.Len.N8
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

def q204 : List RI := [⟨4410, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩]
theorem r204 : E.rootsT (s32.El true) q204 = true := by decide +kernel
theorem g204 : ∀ c, c ∈ q204.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := fun c hc => by
  obtain rfl : c = 4410 := by simpa [q204] using hc
  exact FC.gd_root (r := ⟨4410, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r204 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s32.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c32 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z32 hJ
def q205 : List RI := [⟨328, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩]
theorem r205 : E.rootsT (s36.El false) q205 = true := by decide +kernel
theorem g205 : ∀ c, c ∈ q205.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := FC.gd_set facts geo8 num r205 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c36 false x T hl z36 hT
def q206 : List RI := [⟨332, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨2519, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨4706, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩]
theorem r206 : E.rootsT (s40.El false) q206 = true := by decide +kernel
theorem g206 : ∀ c, c ∈ q206.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := FC.gd_set facts geo8 num r206 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c40 false x T hl z40 hT
def q207 : List RI := [⟨5868, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨5869, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨5870, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩]
theorem r207 : E.rootsT (s40.El true) q207 = true := by decide +kernel
theorem g207 : ∀ c, c ∈ q207.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := FC.gd_set facts geo8 num r207 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c40 true x T hl z40 hT
def q208 : List RI := [⟨365, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩]
theorem r208 : E.rootsT (s7.El false) q208 = true := by decide +kernel
theorem g208 : ∀ c, c ∈ q208.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := fun c hc => by
  obtain rfl : c = 365 := by simpa [q208] using hc
  exact FC.gd_root (r := ⟨365, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r208 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s7.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c7 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z7 hJ
def q209 : List RI := [⟨5463, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩]
theorem r209 : E.rootsT (s7.El true) q209 = true := by decide +kernel
theorem g209 : ∀ c, c ∈ q209.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := fun c hc => by
  obtain rfl : c = 5463 := by simpa [q209] using hc
  exact FC.gd_root (r := ⟨5463, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r209 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s7.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c7 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z7 hJ
def q210 : List RI := [⟨368, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩]
theorem r210 : E.rootsT (s1.El false) q210 = true := by decide +kernel
theorem g210 : ∀ c, c ∈ q210.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := fun c hc => by
  obtain rfl : c = 368 := by simpa [q210] using hc
  exact FC.gd_root (r := ⟨368, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r210 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s1.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_split geo8 refl8 c1 (L' := s1k1) rfl rfl rfl d1_0 false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z1 hJ fun hJ => LocC.root_case geo8 refl8 c1k1 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z1k1 hJ
def q211 : List RI := [⟨374, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩]
theorem r211 : E.rootsT (s33.El false) q211 = true := by decide +kernel
theorem g211 : ∀ c, c ∈ q211.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := FC.gd_set facts geo8 num r211 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c33 false x T hl z33 hT
def q212 : List RI := [⟨5706, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩]
theorem r212 : E.rootsT (s33.El true) q212 = true := by decide +kernel
theorem g212 : ∀ c, c ∈ q212.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := FC.gd_set facts geo8 num r212 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c33 true x T hl z33 hT
def q213 : List RI := [⟨402, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩]
theorem r213 : E.rootsT (s28.El false) q213 = true := by decide +kernel
theorem g213 : ∀ c, c ∈ q213.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := fun c hc => by
  obtain rfl : c = 402 := by simpa [q213] using hc
  exact FC.gd_root (r := ⟨402, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r213 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s28.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c28 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z28 hJ
def q214 : List RI := [⟨2142, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩]
theorem r214 : E.rootsT (s28.El true) q214 = true := by decide +kernel
theorem g214 : ∀ c, c ∈ q214.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := fun c hc => by
  obtain rfl : c = 2142 := by simpa [q214] using hc
  exact FC.gd_root (r := ⟨2142, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r214 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s28.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c28 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z28 hJ
def q215 : List RI := [⟨403, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩]
theorem r215 : E.rootsT (s20.El false) q215 = true := by decide +kernel
theorem g215 : ∀ c, c ∈ q215.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := fun c hc => by
  obtain rfl : c = 403 := by simpa [q215] using hc
  exact FC.gd_root (r := ⟨403, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r215 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s20.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c20 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z20 hJ
/-- the page functions of the roots in this file -/
def R17 : List Nat := q204.map RI.c ++ (q205.map RI.c ++ (q206.map RI.c ++ (q207.map RI.c ++ (q208.map RI.c ++ (q209.map RI.c ++ (q210.map RI.c ++ (q211.map RI.c ++ (q212.map RI.c ++ (q213.map RI.c ++ (q214.map RI.c ++ (q215.map RI.c)))))))))))
theorem G17 : ∀ c, c ∈ R17 → FC.Gd E (14, 1, 20637447) 8 45 c := mem_app g204 (mem_app g205 (mem_app g206 (mem_app g207 (mem_app g208 (mem_app g209 (mem_app g210 (mem_app g211 (mem_app g212 (mem_app g213 (mem_app g214 (g215)))))))))))
end BookCrossing.K8.Len.N8
