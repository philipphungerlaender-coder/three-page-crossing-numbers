import BookCrossing.K8.Len.N11.Cert
import BookCrossing.K8.Len.N11.S12
import BookCrossing.K8.Len.N11.S15
import BookCrossing.K8.Len.N11.S5
namespace BookCrossing.K8.Len.N11
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

def q132 : List RI := [⟨5679, [(20, 1, 21892864)], []⟩, ⟨5733, [(20, 1, 21892864)], []⟩, ⟨5760, [(20, 1, 21892864)], []⟩, ⟨5778, [(20, 1, 21892864)], []⟩, ⟨5787, [(20, 1, 21892864)], []⟩, ⟨5814, [(20, 1, 21892864)], []⟩]
theorem r132 : E.rootsT (fun _ => []) q132 = true := by decide +kernel
theorem g132 : ∀ c, c ∈ q132.map RI.c → FC.Gd E (20, 1, 21438725) 11 100 c := FC.gd_dead facts geo8 num r132 (by decide +kernel)
def q133 : List RI := [⟨5859, [(20, 1, 21892864)], []⟩, ⟨5922, [(20, 1, 21892864)], []⟩, ⟨6021, [(20, 1, 21892864)], []⟩, ⟨6084, [(20, 1, 21892864)], []⟩, ⟨6102, [(20, 1, 21892864)], []⟩, ⟨6111, [(20, 1, 21892864)], []⟩]
theorem r133 : E.rootsT (fun _ => []) q133 = true := by decide +kernel
theorem g133 : ∀ c, c ∈ q133.map RI.c → FC.Gd E (20, 1, 21438725) 11 100 c := FC.gd_dead facts geo8 num r133 (by decide +kernel)
def q134 : List RI := [⟨6165, [(20, 1, 21892864)], []⟩, ⟨6264, [(20, 1, 21892864)], []⟩]
theorem r134 : E.rootsT (fun _ => []) q134 = true := by decide +kernel
theorem g134 : ∀ c, c ∈ q134.map RI.c → FC.Gd E (20, 1, 21438725) 11 100 c := FC.gd_dead facts geo8 num r134 (by decide +kernel)
def q135 : List RI := [⟨1089, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨1819, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨2547, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨3276, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨3277, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨3278, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩]
theorem r135 : E.rootsT (s12.El true) q135 = true := by decide +kernel
theorem g135 : ∀ c, c ∈ q135.map RI.c → FC.Gd E (20, 1, 21438725) 11 100 c := FC.gd_set facts geo8 num r135 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c12 true x T hl z12 hT
def q136 : List RI := [⟨5463, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨5464, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨5465, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩]
theorem r136 : E.rootsT (s12.El true) q136 = true := by decide +kernel
theorem g136 : ∀ c, c ∈ q136.map RI.c → FC.Gd E (20, 1, 21438725) 11 100 c := FC.gd_set facts geo8 num r136 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c12 true x T hl z12 hT
def q137 : List RI := [⟨360, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨361, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨363, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨364, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨365, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨2551, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩]
theorem r137 : E.rootsT (s12.El false) q137 = true := by decide +kernel
theorem g137 : ∀ c, c ∈ q137.map RI.c → FC.Gd E (20, 1, 21438725) 11 100 c := FC.gd_set facts geo8 num r137 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c12 false x T hl z12 hT
def q138 : List RI := [⟨2552, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨2553, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨4738, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨4739, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩]
theorem r138 : E.rootsT (s12.El false) q138 = true := by decide +kernel
theorem g138 : ∀ c, c ∈ q138.map RI.c → FC.Gd E (20, 1, 21438725) 11 100 c := FC.gd_set facts geo8 num r138 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c12 false x T hl z12 hT
def q139 : List RI := [⟨12, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨14, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨1470, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨1471, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨1472, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨3658, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩]
theorem r139 : E.rootsT (s15.El false) q139 = true := by decide +kernel
theorem g139 : ∀ c, c ∈ q139.map RI.c → FC.Gd E (20, 1, 21438725) 11 100 c := FC.gd_set facts geo8 num r139 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c15 false x T hl z15 hT
def q140 : List RI := [⟨5846, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩]
theorem r140 : E.rootsT (s15.El false) q140 = true := by decide +kernel
theorem g140 : ∀ c, c ∈ q140.map RI.c → FC.Gd E (20, 1, 21438725) 11 100 c := FC.gd_set facts geo8 num r140 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c15 false x T hl z15 hT
def q141 : List RI := [⟨972, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨978, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨3165, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨3166, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨5346, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨5352, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩]
theorem r141 : E.rootsT (s15.El true) q141 = true := by decide +kernel
theorem g141 : ∀ c, c ∈ q141.map RI.c → FC.Gd E (20, 1, 21438725) 11 100 c := FC.gd_set facts geo8 num r141 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c15 true x T hl z15 hT
def q142 : List RI := [⟨5354, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩]
theorem r142 : E.rootsT (s15.El true) q142 = true := by decide +kernel
theorem g142 : ∀ c, c ∈ q142.map RI.c → FC.Gd E (20, 1, 21438725) 11 100 c := FC.gd_set facts geo8 num r142 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c15 true x T hl z15 hT
def q143 : List RI := [⟨13, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨255, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨256, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨498, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨499, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨1227, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩]
theorem r143 : E.rootsT (s5.El false) q143 = true := by decide +kernel
theorem g143 : ∀ c, c ∈ q143.map RI.c → FC.Gd E (20, 1, 21438725) 11 100 c := FC.gd_set facts geo8 num r143 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c5 false x T hl z5 hT
/-- the page functions of the roots in this file -/
def R11 : List Nat := q132.map RI.c ++ (q133.map RI.c ++ (q134.map RI.c ++ (q135.map RI.c ++ (q136.map RI.c ++ (q137.map RI.c ++ (q138.map RI.c ++ (q139.map RI.c ++ (q140.map RI.c ++ (q141.map RI.c ++ (q142.map RI.c ++ (q143.map RI.c)))))))))))
theorem G11 : ∀ c, c ∈ R11 → FC.Gd E (20, 1, 21438725) 11 100 c := mem_app g132 (mem_app g133 (mem_app g134 (mem_app g135 (mem_app g136 (mem_app g137 (mem_app g138 (mem_app g139 (mem_app g140 (mem_app g141 (mem_app g142 (g143)))))))))))
end BookCrossing.K8.Len.N11
