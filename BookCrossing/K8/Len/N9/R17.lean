import BookCrossing.K8.Len.N9.Cert
import BookCrossing.K8.Len.N9.S0
import BookCrossing.K8.Len.N9.S10
import BookCrossing.K8.Len.N9.S23
import BookCrossing.K8.Len.N9.S24
import BookCrossing.K8.Len.N9.S30
import BookCrossing.K8.Len.N9.S32
import BookCrossing.K8.Len.N9.S38
namespace BookCrossing.K8.Len.N9
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

def q204 : List RI := [⟨5436, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r204 : E.rootsT (s38.El true) q204 = true := by decide +kernel
theorem g204 : ∀ c, c ∈ q204.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := fun c hc => by
  obtain rfl : c = 5436 := by simpa [q204] using hc
  exact FC.gd_root (r := ⟨5436, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r204 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s38.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c38 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z38 hJ
def q205 : List RI := [⟨325, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨2512, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨4699, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r205 : E.rootsT (s30.El false) q205 = true := by decide +kernel
theorem g205 : ∀ c, c ∈ q205.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := FC.gd_set facts geo8 num r205 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c30 false x T hl z30 hT
def q206 : List RI := [⟨2223, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨2224, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨2225, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r206 : E.rootsT (s30.El true) q206 = true := by decide +kernel
theorem g206 : ∀ c, c ∈ q206.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := FC.gd_set facts geo8 num r206 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c30 true x T hl z30 hT
def q207 : List RI := [⟨326, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r207 : E.rootsT (s32.El false) q207 = true := by decide +kernel
theorem g207 : ∀ c, c ∈ q207.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := fun c hc => by
  obtain rfl : c = 326 := by simpa [q207] using hc
  exact FC.gd_root (r := ⟨326, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r207 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s32.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c32 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z32 hJ
def q208 : List RI := [⟨4410, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r208 : E.rootsT (s32.El true) q208 = true := by decide +kernel
theorem g208 : ∀ c, c ∈ q208.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := fun c hc => by
  obtain rfl : c = 4410 := by simpa [q208] using hc
  exact FC.gd_root (r := ⟨4410, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r208 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s32.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c32 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z32 hJ
def q209 : List RI := [⟨360, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨361, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨362, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r209 : E.rootsT (s23.El false) q209 = true := by decide +kernel
theorem g209 : ∀ c, c ∈ q209.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := FC.gd_set facts geo8 num r209 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c23 false x T hl z23 hT
def q210 : List RI := [⟨2547, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨4734, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r210 : E.rootsT (s23.El true) q210 = true := by decide +kernel
theorem g210 : ∀ c, c ∈ q210.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := FC.gd_set facts geo8 num r210 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c23 true x T hl z23 hT
def q211 : List RI := [⟨365, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r211 : E.rootsT (s10.El false) q211 = true := by decide +kernel
theorem g211 : ∀ c, c ∈ q211.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := fun c hc => by
  obtain rfl : c = 365 := by simpa [q211] using hc
  exact FC.gd_root (r := ⟨365, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r211 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s10.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c10 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z10 hJ
def q212 : List RI := [⟨5463, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r212 : E.rootsT (s10.El true) q212 = true := by decide +kernel
theorem g212 : ∀ c, c ∈ q212.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := fun c hc => by
  obtain rfl : c = 5463 := by simpa [q212] using hc
  exact FC.gd_root (r := ⟨5463, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r212 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s10.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c10 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z10 hJ
def q213 : List RI := [⟨366, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨367, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨2553, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r213 : E.rootsT (s24.El false) q213 = true := by decide +kernel
theorem g213 : ∀ c, c ∈ q213.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := FC.gd_set facts geo8 num r213 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c24 false x T hl z24 hT
def q214 : List RI := [⟨1818, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨1819, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨1820, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨4005, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r214 : E.rootsT (s24.El true) q214 = true := by decide +kernel
theorem g214 : ∀ c, c ∈ q214.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := FC.gd_set facts geo8 num r214 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c24 true x T hl z24 hT
def q215 : List RI := [⟨368, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r215 : E.rootsT (s0.El false) q215 = true := by decide +kernel
theorem g215 : ∀ c, c ∈ q215.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := fun c hc => by
  obtain rfl : c = 368 := by simpa [q215] using hc
  exact FC.gd_root (r := ⟨368, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r215 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s0.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c0 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z0 hJ
/-- the page functions of the roots in this file -/
def R17 : List Nat := q204.map RI.c ++ (q205.map RI.c ++ (q206.map RI.c ++ (q207.map RI.c ++ (q208.map RI.c ++ (q209.map RI.c ++ (q210.map RI.c ++ (q211.map RI.c ++ (q212.map RI.c ++ (q213.map RI.c ++ (q214.map RI.c ++ (q215.map RI.c)))))))))))
theorem G17 : ∀ c, c ∈ R17 → FC.Gd E (16, 1, 21157684) 9 61 c := mem_app g204 (mem_app g205 (mem_app g206 (mem_app g207 (mem_app g208 (mem_app g209 (mem_app g210 (mem_app g211 (mem_app g212 (mem_app g213 (mem_app g214 (g215)))))))))))
end BookCrossing.K8.Len.N9
