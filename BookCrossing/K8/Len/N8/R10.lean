import BookCrossing.K8.Len.N8.Cert
import BookCrossing.K8.Len.N8.S13
import BookCrossing.K8.Len.N8.S18
import BookCrossing.K8.Len.N8.S4
namespace BookCrossing.K8.Len.N8
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

def q120 : List RI := [⟨987, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨988, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨989, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨990, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨1702, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨1703, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩]
theorem r120 : E.rootsT (s13.El true) q120 = true := by decide +kernel
theorem g120 : ∀ c, c ∈ q120.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := FC.gd_set facts geo8 num r120 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c13 true x T hl z13 hT
def q121 : List RI := [⟨1709, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨2430, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨2431, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨2432, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨3888, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨3889, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩]
theorem r121 : E.rootsT (s13.El true) q121 = true := by decide +kernel
theorem g121 : ∀ c, c ∈ q121.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := FC.gd_set facts geo8 num r121 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c13 true x T hl z13 hT
def q122 : List RI := [⟨3890, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨3896, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨4617, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨4618, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨5346, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨5355, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩]
theorem r122 : E.rootsT (s13.El true) q122 = true := by decide +kernel
theorem g122 : ∀ c, c ∈ q122.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := FC.gd_set facts geo8 num r122 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c13 true x T hl z13 hT
def q123 : List RI := [⟨5356, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨5357, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨5363, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨5364, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨6075, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨6077, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩]
theorem r123 : E.rootsT (s13.El true) q123 = true := by decide +kernel
theorem g123 : ∀ c, c ∈ q123.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := FC.gd_set facts geo8 num r123 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c13 true x T hl z13 hT
def q124 : List RI := [⟨6081, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨6082, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨6083, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩]
theorem r124 : E.rootsT (s13.El true) q124 = true := by decide +kernel
theorem g124 : ∀ c, c ∈ q124.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := FC.gd_set facts geo8 num r124 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c13 true x T hl z13 hT
def q125 : List RI := [⟨13, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩]
theorem r125 : E.rootsT (s4.El false) q125 = true := by decide +kernel
theorem g125 : ∀ c, c ∈ q125.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := fun c hc => by
  obtain rfl : c = 13 := by simpa [q125] using hc
  exact FC.gd_root (r := ⟨13, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r125 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s4.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c4 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z4 hJ
def q126 : List RI := [⟨3159, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩]
theorem r126 : E.rootsT (s4.El true) q126 = true := by decide +kernel
theorem g126 : ∀ c, c ∈ q126.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := fun c hc => by
  obtain rfl : c = 3159 := by simpa [q126] using hc
  exact FC.gd_root (r := ⟨3159, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r126 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s4.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c4 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z4 hJ
def q127 : List RI := [⟨15, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨27, [(14, 1, 20637447)], [((14, 1, 29314627), 7)]⟩, ⟨28, [(14, 1, 20637447)], [((14, 1, 29314627), 7)]⟩, ⟨29, [(14, 1, 20637447)], [((14, 1, 29314627), 7)]⟩, ⟨1381, [(14, 1, 20637447)], [((14, 1, 29314627), 5)]⟩, ⟨2199, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩]
theorem r127 : E.rootsT (s18.El true) q127 = true := by decide +kernel
theorem g127 : ∀ c, c ∈ q127.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := FC.gd_set facts geo8 num r127 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c18 true x T hl z18 hT
def q128 : List RI := [⟨2214, [(14, 1, 20637447)], [((14, 1, 29314627), 7)]⟩, ⟨2215, [(14, 1, 20637447)], [((14, 1, 29314627), 7)]⟩, ⟨2216, [(14, 1, 20637447)], [((14, 1, 29314627), 7)]⟩, ⟨2943, [(14, 1, 20637447)], [((14, 1, 29314627), 7)]⟩, ⟨2944, [(14, 1, 20637447)], [((14, 1, 29314627), 7)]⟩, ⟨2945, [(14, 1, 20637447)], [((14, 1, 29314627), 7)]⟩]
theorem r128 : E.rootsT (s18.El true) q128 = true := by decide +kernel
theorem g128 : ∀ c, c ∈ q128.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := FC.gd_set facts geo8 num r128 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c18 true x T hl z18 hT
def q129 : List RI := [⟨2953, [(14, 1, 20637447)], [((14, 1, 29314627), 7)]⟩, ⟨2954, [(14, 1, 20637447)], [((14, 1, 29314627), 7)]⟩, ⟨5140, [(14, 1, 20637447)], [((14, 1, 29314627), 7)]⟩, ⟨5755, [(14, 1, 20637447)], [((14, 1, 29314627), 5)]⟩]
theorem r129 : E.rootsT (s18.El true) q129 = true := by decide +kernel
theorem g129 : ∀ c, c ∈ q129.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := FC.gd_set facts geo8 num r129 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c18 true x T hl z18 hT
def q130 : List RI := [⟨81, [(14, 1, 20637447)], [((14, 1, 29314627), 1)]⟩, ⟨82, [(14, 1, 20637447)], [((14, 1, 29314627), 1)]⟩, ⟨85, [(14, 1, 20637447)], [((14, 1, 29314627), 1)]⟩, ⟨973, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨1701, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨2268, [(14, 1, 20637447)], [((14, 1, 29314627), 1)]⟩]
theorem r130 : E.rootsT (s18.El false) q130 = true := by decide +kernel
theorem g130 : ∀ c, c ∈ q130.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := FC.gd_set facts geo8 num r130 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c18 false x T hl z18 hT
def q131 : List RI := [⟨2269, [(14, 1, 20637447)], [((14, 1, 29314627), 1)]⟩, ⟨2272, [(14, 1, 20637447)], [((14, 1, 29314627), 1)]⟩, ⟨2515, [(14, 1, 20637447)], [((14, 1, 29314627), 1)]⟩, ⟨2516, [(14, 1, 20637447)], [((14, 1, 29314627), 1)]⟩, ⟨2991, [(14, 1, 20637447)], [((14, 1, 29314627), 3)]⟩, ⟨2992, [(14, 1, 20637447)], [((14, 1, 29314627), 3)]⟩]
theorem r131 : E.rootsT (s18.El false) q131 = true := by decide +kernel
theorem g131 : ∀ c, c ∈ q131.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := FC.gd_set facts geo8 num r131 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c18 false x T hl z18 hT
/-- the page functions of the roots in this file -/
def R10 : List Nat := q120.map RI.c ++ (q121.map RI.c ++ (q122.map RI.c ++ (q123.map RI.c ++ (q124.map RI.c ++ (q125.map RI.c ++ (q126.map RI.c ++ (q127.map RI.c ++ (q128.map RI.c ++ (q129.map RI.c ++ (q130.map RI.c ++ (q131.map RI.c)))))))))))
theorem G10 : ∀ c, c ∈ R10 → FC.Gd E (14, 1, 20637447) 8 45 c := mem_app g120 (mem_app g121 (mem_app g122 (mem_app g123 (mem_app g124 (mem_app g125 (mem_app g126 (mem_app g127 (mem_app g128 (mem_app g129 (mem_app g130 (g131)))))))))))
end BookCrossing.K8.Len.N8
