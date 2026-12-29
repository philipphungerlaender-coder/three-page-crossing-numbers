import BookCrossing.K8.Len.N9.Cert
import BookCrossing.K8.Len.N9.S13
import BookCrossing.K8.Len.N9.S6
namespace BookCrossing.K8.Len.N9
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

def q120 : List RI := [⟨9, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨10, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨11, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨16, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨17, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨255, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r120 : E.rootsT (s6.El true) q120 = true := by decide +kernel
theorem g120 : ∀ c, c ∈ q120.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := FC.gd_set facts geo8 num r120 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c6 true x T hl z6 hT
def q121 : List RI := [⟨1254, [(16, 1, 21157684)], [((16, 1, 28101436), 4)]⟩, ⟨1988, [(16, 1, 21157684)], [((16, 1, 28101436), 4)]⟩, ⟨2196, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨2197, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨2198, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨2199, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r121 : E.rootsT (s6.El true) q121 = true := by decide +kernel
theorem g121 : ∀ c, c ∈ q121.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := FC.gd_set facts geo8 num r121 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c6 true x T hl z6 hT
def q122 : List RI := [⟨2203, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨2442, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨3441, [(16, 1, 21157684)], [((16, 1, 28101436), 4)]⟩, ⟨4175, [(16, 1, 21157684)], [((16, 1, 28101436), 4)]⟩, ⟨4383, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨4384, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r122 : E.rootsT (s6.El true) q122 = true := by decide +kernel
theorem g122 : ∀ c, c ∈ q122.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := FC.gd_set facts geo8 num r122 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c6 true x T hl z6 hT
def q123 : List RI := [⟨4385, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨4386, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨4389, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨4390, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨4391, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨4629, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r123 : E.rootsT (s6.El true) q123 = true := by decide +kernel
theorem g123 : ∀ c, c ∈ q123.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := FC.gd_set facts geo8 num r123 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c6 true x T hl z6 hT
def q124 : List RI := [⟨4899, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨5628, [(16, 1, 21157684)], [((16, 1, 28101436), 4)]⟩]
theorem r124 : E.rootsT (s6.El true) q124 = true := by decide +kernel
theorem g124 : ∀ c, c ∈ q124.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := FC.gd_set facts geo8 num r124 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c6 true x T hl z6 hT
def q125 : List RI := [⟨243, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨244, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨245, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨973, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨974, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨981, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r125 : E.rootsT (s6.El false) q125 = true := by decide +kernel
theorem g125 : ∀ c, c ∈ q125.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := FC.gd_set facts geo8 num r125 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c6 false x T hl z6 hT
def q126 : List RI := [⟨982, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨983, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨1073, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨1074, [(16, 1, 21157684)], [((16, 1, 28101436), 4)]⟩, ⟨1075, [(16, 1, 21157684)], [((16, 1, 28101436), 4)]⟩, ⟨1076, [(16, 1, 21157684)], [((16, 1, 28101436), 4)]⟩]
theorem r126 : E.rootsT (s6.El false) q126 = true := by decide +kernel
theorem g126 : ∀ c, c ∈ q126.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := FC.gd_set facts geo8 num r126 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c6 false x T hl z6 hT
def q127 : List RI := [⟨1703, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨2430, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨2431, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨2432, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨3888, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨3889, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r127 : E.rootsT (s6.El false) q127 = true := by decide +kernel
theorem g127 : ∀ c, c ∈ q127.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := FC.gd_set facts geo8 num r127 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c6 false x T hl z6 hT
def q128 : List RI := [⟨3890, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨4617, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨4618, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨4619, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨6075, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨6077, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r128 : E.rootsT (s6.El false) q128 = true := by decide +kernel
theorem g128 : ∀ c, c ∈ q128.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := FC.gd_set facts geo8 num r128 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c6 false x T hl z6 hT
def q129 : List RI := [⟨6180, [(16, 1, 21157684)], [((16, 1, 28101436), 4)]⟩, ⟨6181, [(16, 1, 21157684)], [((16, 1, 28101436), 4)]⟩]
theorem r129 : E.rootsT (s6.El false) q129 = true := by decide +kernel
theorem g129 : ∀ c, c ∈ q129.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := FC.gd_set facts geo8 num r129 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c6 false x T hl z6 hT
def q130 : List RI := [⟨12, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨14, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨174, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨176, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨741, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨743, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r130 : E.rootsT (s13.El false) q130 = true := by decide +kernel
theorem g130 : ∀ c, c ∈ q130.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := FC.gd_set facts geo8 num r130 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c13 false x T hl z13 hT
def q131 : List RI := [⟨984, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨1714, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨2925, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨2927, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨2928, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨2931, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r131 : E.rootsT (s13.El false) q131 = true := by decide +kernel
theorem g131 : ∀ c, c ∈ q131.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := FC.gd_set facts geo8 num r131 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c13 false x T hl z13 hT
/-- the page functions of the roots in this file -/
def R10 : List Nat := q120.map RI.c ++ (q121.map RI.c ++ (q122.map RI.c ++ (q123.map RI.c ++ (q124.map RI.c ++ (q125.map RI.c ++ (q126.map RI.c ++ (q127.map RI.c ++ (q128.map RI.c ++ (q129.map RI.c ++ (q130.map RI.c ++ (q131.map RI.c)))))))))))
theorem G10 : ∀ c, c ∈ R10 → FC.Gd E (16, 1, 21157684) 9 61 c := mem_app g120 (mem_app g121 (mem_app g122 (mem_app g123 (mem_app g124 (mem_app g125 (mem_app g126 (mem_app g127 (mem_app g128 (mem_app g129 (mem_app g130 (g131)))))))))))
end BookCrossing.K8.Len.N9
