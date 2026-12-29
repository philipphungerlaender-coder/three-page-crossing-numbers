import BookCrossing.K8.Len.N13.Cert
import BookCrossing.K8.Len.N13.S23
import BookCrossing.K8.Len.N13.S5
import BookCrossing.K8.Len.N13.S6
namespace BookCrossing.K8.Len.N13
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

def q132 : List RI := [⟨5859, [(24, 1, 23200615)], []⟩, ⟨5922, [(24, 1, 23200615)], []⟩, ⟨6021, [(24, 1, 23200615)], []⟩, ⟨6084, [(24, 1, 23200615)], []⟩, ⟨6102, [(24, 1, 23200615)], []⟩, ⟨6111, [(24, 1, 23200615)], []⟩]
theorem r132 : E.rootsT (fun _ => []) q132 = true := by decide +kernel
theorem g132 : ∀ c, c ∈ q132.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := FC.gd_dead facts geo8 num r132 (by decide +kernel)
def q133 : List RI := [⟨6165, [(24, 1, 23200615)], []⟩, ⟨6264, [(24, 1, 23200615)], []⟩]
theorem r133 : E.rootsT (fun _ => []) q133 = true := by decide +kernel
theorem g133 : ∀ c, c ∈ q133.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := FC.gd_dead facts geo8 num r133 (by decide +kernel)
def q134 : List RI := [⟨3, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨4, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨5, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r134 : E.rootsT (s23.El false) q134 = true := by decide +kernel
theorem g134 : ∀ c, c ∈ q134.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := FC.gd_set facts geo8 num r134 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c23 false x T hl z23 hT
def q135 : List RI := [⟨729, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨2916, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨5103, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r135 : E.rootsT (s23.El true) q135 = true := by decide +kernel
theorem g135 : ∀ c, c ∈ q135.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := FC.gd_set facts geo8 num r135 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c23 true x T hl z23 hT
def q136 : List RI := [⟨12, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨13, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨14, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨2200, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨2943, [(24, 1, 22871629)], [((24, 1, 26819453), 7)]⟩, ⟨2945, [(24, 1, 22871629)], [((24, 1, 26819453), 7)]⟩]
theorem r136 : E.rootsT (s6.El false) q136 = true := by decide +kernel
theorem g136 : ∀ c, c ∈ q136.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := FC.gd_set facts geo8 num r136 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c6 false x T hl z6 hT
def q137 : List RI := [⟨85, [(24, 1, 22871629)], [((24, 1, 26819453), 1)]⟩, ⟨972, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨3159, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨3160, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨4459, [(24, 1, 22871629)], [((24, 1, 26819453), 1)]⟩, ⟨4703, [(24, 1, 22871629)], [((24, 1, 26819453), 1)]⟩]
theorem r137 : E.rootsT (s6.El true) q137 = true := by decide +kernel
theorem g137 : ∀ c, c ∈ q137.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := FC.gd_set facts geo8 num r137 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c6 true x T hl z6 hT
def q138 : List RI := [⟨5346, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r138 : E.rootsT (s6.El true) q138 = true := by decide +kernel
theorem g138 : ∀ c, c ∈ q138.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := FC.gd_set facts geo8 num r138 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c6 true x T hl z6 hT
def q139 : List RI := [⟨114, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨115, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨130, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨131, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨132, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨133, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r139 : E.rootsT (s5.El false) q139 = true := by decide +kernel
theorem g139 : ∀ c, c ∈ q139.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := FC.gd_set facts geo8 num r139 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c5 false x T hl z5 hT
def q140 : List RI := [⟨369, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨370, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨371, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨372, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨373, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨374, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r140 : E.rootsT (s5.El false) q140 = true := by decide +kernel
theorem g140 : ∀ c, c ∈ q140.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := FC.gd_set facts geo8 num r140 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c5 false x T hl z5 hT
def q141 : List RI := [⟨459, [(24, 1, 22871629)], [((24, 1, 26819453), 3)]⟩, ⟨618, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨619, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨862, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨1098, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨1099, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r141 : E.rootsT (s5.El false) q141 = true := by decide +kernel
theorem g141 : ∀ c, c ∈ q141.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := FC.gd_set facts geo8 num r141 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c5 false x T hl z5 hT
def q142 : List RI := [⟨1100, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨1101, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨1102, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨1103, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨1104, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨1347, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r142 : E.rootsT (s5.El false) q142 = true := by decide +kernel
theorem g142 : ∀ c, c ∈ q142.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := FC.gd_set facts geo8 num r142 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c5 false x T hl z5 hT
def q143 : List RI := [⟨1348, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨1349, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨1618, [(24, 1, 22871629)], [((24, 1, 26819453), 4)]⟩, ⟨1833, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨1834, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨2320, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r143 : E.rootsT (s5.El false) q143 = true := by decide +kernel
theorem g143 : ∀ c, c ∈ q143.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := FC.gd_set facts geo8 num r143 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c5 false x T hl z5 hT
/-- the page functions of the roots in this file -/
def R11 : List Nat := q132.map RI.c ++ (q133.map RI.c ++ (q134.map RI.c ++ (q135.map RI.c ++ (q136.map RI.c ++ (q137.map RI.c ++ (q138.map RI.c ++ (q139.map RI.c ++ (q140.map RI.c ++ (q141.map RI.c ++ (q142.map RI.c ++ (q143.map RI.c)))))))))))
theorem G11 : ∀ c, c ∈ R11 → FC.Gd E (24, 1, 22871629) 13 149 c := mem_app g132 (mem_app g133 (mem_app g134 (mem_app g135 (mem_app g136 (mem_app g137 (mem_app g138 (mem_app g139 (mem_app g140 (mem_app g141 (mem_app g142 (g143)))))))))))
end BookCrossing.K8.Len.N13
