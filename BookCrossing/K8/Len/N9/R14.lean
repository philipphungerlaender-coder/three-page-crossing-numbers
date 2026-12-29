import BookCrossing.K8.Len.N9.Cert
import BookCrossing.K8.Len.N9.S14
import BookCrossing.K8.Len.N9.S20
import BookCrossing.K8.Len.N9.S22
import BookCrossing.K8.Len.N9.S42
import BookCrossing.K8.Len.N9.S46
namespace BookCrossing.K8.Len.N9
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

def q168 : List RI := [⟨6156, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r168 : E.rootsT (s14.El true) q168 = true := by decide +kernel
theorem g168 : ∀ c, c ∈ q168.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := fun c hc => by
  obtain rfl : c = 6156 := by simpa [q168] using hc
  exact FC.gd_root (r := ⟨6156, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r168 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s14.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c14 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z14 hJ
def q169 : List RI := [⟨2133, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨2134, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨2135, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨2137, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨3591, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨3592, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r169 : E.rootsT (s20.El true) q169 = true := by decide +kernel
theorem g169 : ∀ c, c ∈ q169.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := FC.gd_set facts geo8 num r169 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c20 true x T hl z20 hT
def q170 : List RI := [⟨3593, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨4320, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨4321, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨4322, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨4324, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨4341, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r170 : E.rootsT (s20.El true) q170 = true := by decide +kernel
theorem g170 : ∀ c, c ∈ q170.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := FC.gd_set facts geo8 num r170 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c20 true x T hl z20 hT
def q171 : List RI := [⟨6508, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨6509, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨6511, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r171 : E.rootsT (s20.El true) q171 = true := by decide +kernel
theorem g171 : ∀ c, c ∈ q171.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := FC.gd_set facts geo8 num r171 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c20 true x T hl z20 hT
def q172 : List RI := [⟨157, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨159, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨160, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨1375, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨2344, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨2346, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r172 : E.rootsT (s20.El false) q172 = true := by decide +kernel
theorem g172 : ∀ c, c ∈ q172.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := FC.gd_set facts geo8 num r172 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c20 false x T hl z20 hT
def q173 : List RI := [⟨2347, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨2348, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨3075, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨3076, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨3077, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨4531, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r173 : E.rootsT (s20.El false) q173 = true := by decide +kernel
theorem g173 : ∀ c, c ∈ q173.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := FC.gd_set facts geo8 num r173 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c20 false x T hl z20 hT
def q174 : List RI := [⟨4533, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨4534, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨4535, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r174 : E.rootsT (s20.El false) q174 = true := by decide +kernel
theorem g174 : ∀ c, c ∈ q174.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := FC.gd_set facts geo8 num r174 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c20 false x T hl z20 hT
def q175 : List RI := [⟨53, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r175 : E.rootsT (s22.El false) q175 = true := by decide +kernel
theorem g175 : ∀ c, c ∈ q175.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := FC.gd_set facts geo8 num r175 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c22 false x T hl z22 hT
def q176 : List RI := [⟨6399, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r176 : E.rootsT (s22.El true) q176 = true := by decide +kernel
theorem g176 : ∀ c, c ∈ q176.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := FC.gd_set facts geo8 num r176 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c22 true x T hl z22 hT
def q177 : List RI := [⟨1011, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨3198, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨5385, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r177 : E.rootsT (s42.El false) q177 = true := by decide +kernel
theorem g177 : ∀ c, c ∈ q177.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := FC.gd_set facts geo8 num r177 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c42 false x T hl z42 hT
def q178 : List RI := [⟨1065, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨1066, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨1067, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r178 : E.rootsT (s42.El true) q178 = true := by decide +kernel
theorem g178 : ∀ c, c ∈ q178.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := FC.gd_set facts geo8 num r178 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c42 true x T hl z42 hT
def q179 : List RI := [⟨83, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r179 : E.rootsT (s46.El false) q179 = true := by decide +kernel
theorem g179 : ∀ c, c ∈ q179.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := fun c hc => by
  obtain rfl : c = 83 := by simpa [q179] using hc
  exact FC.gd_root (r := ⟨83, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r179 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s46.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c46 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z46 hJ
/-- the page functions of the roots in this file -/
def R14 : List Nat := q168.map RI.c ++ (q169.map RI.c ++ (q170.map RI.c ++ (q171.map RI.c ++ (q172.map RI.c ++ (q173.map RI.c ++ (q174.map RI.c ++ (q175.map RI.c ++ (q176.map RI.c ++ (q177.map RI.c ++ (q178.map RI.c ++ (q179.map RI.c)))))))))))
theorem G14 : ∀ c, c ∈ R14 → FC.Gd E (16, 1, 21157684) 9 61 c := mem_app g168 (mem_app g169 (mem_app g170 (mem_app g171 (mem_app g172 (mem_app g173 (mem_app g174 (mem_app g175 (mem_app g176 (mem_app g177 (mem_app g178 (g179)))))))))))
end BookCrossing.K8.Len.N9
