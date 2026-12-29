import BookCrossing.K8.Len.N7.Cert
import BookCrossing.K8.Len.N7.S13
import BookCrossing.K8.Len.N7.S3
import BookCrossing.K8.Len.N7.S8
namespace BookCrossing.K8.Len.N7
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

def q120 : List RI := [⟨2196, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨2197, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨2198, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨2202, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨2203, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨4383, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r120 : E.rootsT (s8.El true) q120 = true := by decide +kernel
theorem g120 : ∀ c, c ∈ q120.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r120 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c8 true x T hl z8 hT
def q121 : List RI := [⟨4384, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨4385, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨4386, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨4389, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨4390, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨4391, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r121 : E.rootsT (s8.El true) q121 = true := by decide +kernel
theorem g121 : ∀ c, c ∈ q121.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r121 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c8 true x T hl z8 hT
def q122 : List RI := [⟨243, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨244, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨245, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨567, [(12, 1, 20423523)], [((12, 1, 31125496), 1)]⟩, ⟨974, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨1702, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r122 : E.rootsT (s8.El false) q122 = true := by decide +kernel
theorem g122 : ∀ c, c ∈ q122.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r122 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c8 false x T hl z8 hT
def q123 : List RI := [⟨1703, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨2430, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨2431, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨2432, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨2754, [(12, 1, 20423523)], [((12, 1, 31125496), 1)]⟩, ⟨3889, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r123 : E.rootsT (s8.El false) q123 = true := by decide +kernel
theorem g123 : ∀ c, c ∈ q123.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r123 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c8 false x T hl z8 hT
def q124 : List RI := [⟨3890, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨4617, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨4618, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨4619, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨4941, [(12, 1, 20423523)], [((12, 1, 31125496), 1)]⟩, ⟨6077, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r124 : E.rootsT (s8.El false) q124 = true := by decide +kernel
theorem g124 : ∀ c, c ∈ q124.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r124 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c8 false x T hl z8 hT
def q125 : List RI := [⟨12, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨14, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨15, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨16, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨17, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨1475, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r125 : E.rootsT (s13.El false) q125 = true := by decide +kernel
theorem g125 : ∀ c, c ∈ q125.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r125 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c13 false x T hl z13 hT
def q126 : List RI := [⟨2199, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨3657, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨3662, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨5841, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨5843, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨5847, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r126 : E.rootsT (s13.El false) q126 = true := by decide +kernel
theorem g126 : ∀ c, c ∈ q126.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r126 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c13 false x T hl z13 hT
def q127 : List RI := [⟨5848, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨5849, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r127 : E.rootsT (s13.El false) q127 = true := by decide +kernel
theorem g127 : ∀ c, c ∈ q127.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r127 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c13 false x T hl z13 hT
def q128 : List RI := [⟨251, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨972, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨973, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨979, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨1701, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨1709, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r128 : E.rootsT (s13.El true) q128 = true := by decide +kernel
theorem g128 : ∀ c, c ∈ q128.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r128 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c13 true x T hl z13 hT
def q129 : List RI := [⟨3888, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨3896, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨4625, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨5346, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨6075, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨6081, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r129 : E.rootsT (s13.El true) q129 = true := by decide +kernel
theorem g129 : ∀ c, c ∈ q129.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r129 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c13 true x T hl z13 hT
def q130 : List RI := [⟨6082, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩, ⟨6083, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r130 : E.rootsT (s13.El true) q130 = true := by decide +kernel
theorem g130 : ∀ c, c ∈ q130.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := FC.gd_set facts geo8 num r130 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c13 true x T hl z13 hT
def q131 : List RI := [⟨13, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩]
theorem r131 : E.rootsT (s3.El false) q131 = true := by decide +kernel
theorem g131 : ∀ c, c ∈ q131.map RI.c → FC.Gd E (12, 1, 20423523) 7 31 c := fun c hc => by
  obtain rfl : c = 13 := by simpa [q131] using hc
  exact FC.gd_root (r := ⟨13, [(12, 1, 20423523)], [((12, 1, 31125496), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r131 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s3.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c3 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z3 hJ
/-- the page functions of the roots in this file -/
def R10 : List Nat := q120.map RI.c ++ (q121.map RI.c ++ (q122.map RI.c ++ (q123.map RI.c ++ (q124.map RI.c ++ (q125.map RI.c ++ (q126.map RI.c ++ (q127.map RI.c ++ (q128.map RI.c ++ (q129.map RI.c ++ (q130.map RI.c ++ (q131.map RI.c)))))))))))
theorem G10 : ∀ c, c ∈ R10 → FC.Gd E (12, 1, 20423523) 7 31 c := mem_app g120 (mem_app g121 (mem_app g122 (mem_app g123 (mem_app g124 (mem_app g125 (mem_app g126 (mem_app g127 (mem_app g128 (mem_app g129 (mem_app g130 (g131)))))))))))
end BookCrossing.K8.Len.N7
