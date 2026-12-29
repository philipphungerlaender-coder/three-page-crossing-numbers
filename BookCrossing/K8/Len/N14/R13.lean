import BookCrossing.K8.Len.N14.Cert
import BookCrossing.K8.Len.N14.S6
namespace BookCrossing.K8.Len.N14
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

def q156 : List RI := [⟨5511, [(26, 1, 95595707)], []⟩, ⟨5517, [(26, 1, 95595707)], []⟩, ⟨5535, [(26, 1, 95595707)], []⟩, ⟨5538, [(26, 1, 95595707)], []⟩, ⟨5544, [(26, 1, 95595707)], []⟩]
theorem r156 : E.rootsT (fun _ => []) q156 = true := by decide +kernel
theorem g156 : ∀ c, c ∈ q156.map RI.c → FC.Gd E (26, 1, 94461600) 14 177 c := FC.gd_dead facts geo8 num r156 (by decide +kernel)
def q157 : List RI := [⟨5592, [(26, 1, 95595707)], []⟩, ⟨5598, [(26, 1, 95595707)], []⟩, ⟨5616, [(26, 1, 95595707)], []⟩, ⟨5619, [(26, 1, 95595707)], []⟩, ⟨5625, [(26, 1, 95595707)], []⟩]
theorem r157 : E.rootsT (fun _ => []) q157 = true := by decide +kernel
theorem g157 : ∀ c, c ∈ q157.map RI.c → FC.Gd E (26, 1, 94461600) 14 177 c := FC.gd_dead facts geo8 num r157 (by decide +kernel)
def q158 : List RI := [⟨5652, [(26, 1, 95595707)], []⟩, ⟨5670, [(26, 1, 95595707)], []⟩, ⟨5673, [(26, 1, 95595707)], []⟩, ⟨5679, [(26, 1, 95595707)], []⟩, ⟨5733, [(26, 1, 95595707)], []⟩]
theorem r158 : E.rootsT (fun _ => []) q158 = true := by decide +kernel
theorem g158 : ∀ c, c ∈ q158.map RI.c → FC.Gd E (26, 1, 94461600) 14 177 c := FC.gd_dead facts geo8 num r158 (by decide +kernel)
def q159 : List RI := [⟨5760, [(26, 1, 95595707)], []⟩, ⟨5778, [(26, 1, 95595707)], []⟩, ⟨5787, [(26, 1, 95595707)], []⟩, ⟨5814, [(26, 1, 95595707)], []⟩, ⟨5859, [(26, 1, 95595707)], []⟩]
theorem r159 : E.rootsT (fun _ => []) q159 = true := by decide +kernel
theorem g159 : ∀ c, c ∈ q159.map RI.c → FC.Gd E (26, 1, 94461600) 14 177 c := FC.gd_dead facts geo8 num r159 (by decide +kernel)
def q160 : List RI := [⟨5922, [(26, 1, 95595707)], []⟩, ⟨6021, [(26, 1, 95595707)], []⟩, ⟨6084, [(26, 1, 95595707)], []⟩, ⟨6102, [(26, 1, 95595707)], []⟩, ⟨6111, [(26, 1, 95595707)], []⟩]
theorem r160 : E.rootsT (fun _ => []) q160 = true := by decide +kernel
theorem g160 : ∀ c, c ∈ q160.map RI.c → FC.Gd E (26, 1, 94461600) 14 177 c := FC.gd_dead facts geo8 num r160 (by decide +kernel)
def q161 : List RI := [⟨6165, [(26, 1, 95595707)], []⟩, ⟨6264, [(26, 1, 95595707)], []⟩, ⟨6345, [(26, 1, 95595707)], []⟩]
theorem r161 : E.rootsT (fun _ => []) q161 = true := by decide +kernel
theorem g161 : ∀ c, c ∈ q161.map RI.c → FC.Gd E (26, 1, 94461600) 14 177 c := FC.gd_dead facts geo8 num r161 (by decide +kernel)
def q162 : List RI := [⟨3, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩, ⟨12, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩, ⟨13, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩, ⟨14, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩, ⟨27, [(26, 1, 94461600)], [((26, 1, 109204983), 7)]⟩]
theorem r162 : E.rootsT (s6.El false) q162 = true := by decide +kernel
theorem g162 : ∀ c, c ∈ q162.map RI.c → FC.Gd E (26, 1, 94461600) 14 177 c := FC.gd_set facts geo8 num r162 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c6 false x T hl z6 hT
def q163 : List RI := [⟨28, [(26, 1, 94461600)], [((26, 1, 109204983), 7)]⟩, ⟨29, [(26, 1, 94461600)], [((26, 1, 109204983), 7)]⟩, ⟨35, [(26, 1, 94461600)], [((26, 1, 109204983), 7)]⟩, ⟨1471, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩, ⟨2200, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩]
theorem r163 : E.rootsT (s6.El false) q163 = true := by decide +kernel
theorem g163 : ∀ c, c ∈ q163.map RI.c → FC.Gd E (26, 1, 94461600) 14 177 c := FC.gd_set facts geo8 num r163 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c6 false x T hl z6 hT
def q164 : List RI := [⟨2214, [(26, 1, 94461600)], [((26, 1, 109204983), 7)]⟩, ⟨2215, [(26, 1, 94461600)], [((26, 1, 109204983), 7)]⟩, ⟨2216, [(26, 1, 94461600)], [((26, 1, 109204983), 7)]⟩, ⟨2222, [(26, 1, 94461600)], [((26, 1, 109204983), 7)]⟩, ⟨2943, [(26, 1, 94461600)], [((26, 1, 109204983), 7)]⟩]
theorem r164 : E.rootsT (s6.El false) q164 = true := by decide +kernel
theorem g164 : ∀ c, c ∈ q164.map RI.c → FC.Gd E (26, 1, 94461600) 14 177 c := FC.gd_set facts geo8 num r164 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c6 false x T hl z6 hT
def q165 : List RI := [⟨2945, [(26, 1, 94461600)], [((26, 1, 109204983), 7)]⟩, ⟨3658, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩, ⟨5140, [(26, 1, 94461600)], [((26, 1, 109204983), 7)]⟩]
theorem r165 : E.rootsT (s6.El false) q165 = true := by decide +kernel
theorem g165 : ∀ c, c ∈ q165.map RI.c → FC.Gd E (26, 1, 94461600) 14 177 c := FC.gd_set facts geo8 num r165 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c6 false x T hl z6 hT
def q166 : List RI := [⟨81, [(26, 1, 94461600)], [((26, 1, 109204983), 1)]⟩, ⟨82, [(26, 1, 94461600)], [((26, 1, 109204983), 1)]⟩, ⟨85, [(26, 1, 94461600)], [((26, 1, 109204983), 1)]⟩, ⟨729, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩, ⟨972, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩]
theorem r166 : E.rootsT (s6.El true) q166 = true := by decide +kernel
theorem g166 : ∀ c, c ∈ q166.map RI.c → FC.Gd E (26, 1, 94461600) 14 177 c := FC.gd_set facts geo8 num r166 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c6 true x T hl z6 hT
def q167 : List RI := [⟨2268, [(26, 1, 94461600)], [((26, 1, 109204983), 1)]⟩, ⟨2269, [(26, 1, 94461600)], [((26, 1, 109204983), 1)]⟩, ⟨2516, [(26, 1, 94461600)], [((26, 1, 109204983), 1)]⟩, ⟨3159, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩, ⟨3160, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩]
theorem r167 : E.rootsT (s6.El true) q167 = true := by decide +kernel
theorem g167 : ∀ c, c ∈ q167.map RI.c → FC.Gd E (26, 1, 94461600) 14 177 c := FC.gd_set facts geo8 num r167 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c6 true x T hl z6 hT
/-- the page functions of the roots in this file -/
def R13 : List Nat := q156.map RI.c ++ (q157.map RI.c ++ (q158.map RI.c ++ (q159.map RI.c ++ (q160.map RI.c ++ (q161.map RI.c ++ (q162.map RI.c ++ (q163.map RI.c ++ (q164.map RI.c ++ (q165.map RI.c ++ (q166.map RI.c ++ (q167.map RI.c)))))))))))
theorem G13 : ∀ c, c ∈ R13 → FC.Gd E (26, 1, 94461600) 14 177 c := mem_app g156 (mem_app g157 (mem_app g158 (mem_app g159 (mem_app g160 (mem_app g161 (mem_app g162 (mem_app g163 (mem_app g164 (mem_app g165 (mem_app g166 (g167)))))))))))
end BookCrossing.K8.Len.N14
