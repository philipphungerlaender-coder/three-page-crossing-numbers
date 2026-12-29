import BookCrossing.K8.Len.N11.Cert
import BookCrossing.K8.Len.N11.S5
import BookCrossing.K8.Len.N11.S7
namespace BookCrossing.K8.Len.N11
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

def q144 : List RI := [⟨1228, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨1475, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨1714, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨1958, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨2443, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨2685, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩]
theorem r144 : E.rootsT (s5.El false) q144 = true := by decide +kernel
theorem g144 : ∀ c, c ∈ q144.map RI.c → FC.Gd E (20, 1, 21438725) 11 100 c := FC.gd_set facts geo8 num r144 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c5 false x T hl z5 hT
def q145 : List RI := [⟨2686, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨3414, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨3415, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨3657, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨3659, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨3662, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩]
theorem r145 : E.rootsT (s5.El false) q145 = true := by decide +kernel
theorem g145 : ∀ c, c ∈ q145.map RI.c → FC.Gd E (20, 1, 21438725) 11 100 c := FC.gd_set facts geo8 num r145 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c5 false x T hl z5 hT
def q146 : List RI := [⟨3901, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨4145, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨4629, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨4630, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨4872, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨4873, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩]
theorem r146 : E.rootsT (s5.El false) q146 = true := by decide +kernel
theorem g146 : ∀ c, c ∈ q146.map RI.c → FC.Gd E (20, 1, 21438725) 11 100 c := FC.gd_set facts geo8 num r146 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c5 false x T hl z5 hT
def q147 : List RI := [⟨5601, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨5602, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨5841, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨6087, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨6088, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨6330, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩]
theorem r147 : E.rootsT (s5.El false) q147 = true := by decide +kernel
theorem g147 : ∀ c, c ∈ q147.map RI.c → FC.Gd E (20, 1, 21438725) 11 100 c := FC.gd_set facts geo8 num r147 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c5 false x T hl z5 hT
def q148 : List RI := [⟨6332, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩]
theorem r148 : E.rootsT (s5.El false) q148 = true := by decide +kernel
theorem g148 : ∀ c, c ∈ q148.map RI.c → FC.Gd E (20, 1, 21438725) 11 100 c := FC.gd_set facts geo8 num r148 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c5 false x T hl z5 hT
def q149 : List RI := [⟨251, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨979, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨981, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨983, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨989, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨990, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩]
theorem r149 : E.rootsT (s5.El true) q149 = true := by decide +kernel
theorem g149 : ∀ c, c ∈ q149.map RI.c → FC.Gd E (20, 1, 21438725) 11 100 c := FC.gd_set facts geo8 num r149 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c5 true x T hl z5 hT
def q150 : List RI := [⟨991, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨992, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨993, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨994, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨995, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨996, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩]
theorem r150 : E.rootsT (s5.El true) q150 = true := by decide +kernel
theorem g150 : ∀ c, c ∈ q150.map RI.c → FC.Gd E (20, 1, 21438725) 11 100 c := FC.gd_set facts geo8 num r150 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c5 true x T hl z5 hT
def q151 : List RI := [⟨998, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨3159, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨3168, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨3169, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨3170, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨3174, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩]
theorem r151 : E.rootsT (s5.El true) q151 = true := by decide +kernel
theorem g151 : ∀ c, c ∈ q151.map RI.c → FC.Gd E (20, 1, 21438725) 11 100 c := FC.gd_set facts geo8 num r151 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c5 true x T hl z5 hT
def q152 : List RI := [⟨3175, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨3176, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨3177, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨3178, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨3179, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨3180, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩]
theorem r152 : E.rootsT (s5.El true) q152 = true := by decide +kernel
theorem g152 : ∀ c, c ∈ q152.map RI.c → FC.Gd E (20, 1, 21438725) 11 100 c := FC.gd_set facts geo8 num r152 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c5 true x T hl z5 hT
def q153 : List RI := [⟨3181, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨3182, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨5353, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨5370, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨5372, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨6081, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩]
theorem r153 : E.rootsT (s5.El true) q153 = true := by decide +kernel
theorem g153 : ∀ c, c ∈ q153.map RI.c → FC.Gd E (20, 1, 21438725) 11 100 c := FC.gd_set facts geo8 num r153 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c5 true x T hl z5 hT
def q154 : List RI := [⟨6082, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩]
theorem r154 : E.rootsT (s5.El true) q154 = true := by decide +kernel
theorem g154 : ∀ c, c ∈ q154.map RI.c → FC.Gd E (20, 1, 21438725) 11 100 c := FC.gd_set facts geo8 num r154 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c5 true x T hl z5 hT
def q155 : List RI := [⟨17, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨741, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨742, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨743, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨2199, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨2925, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩]
theorem r155 : E.rootsT (s7.El true) q155 = true := by decide +kernel
theorem g155 : ∀ c, c ∈ q155.map RI.c → FC.Gd E (20, 1, 21438725) 11 100 c := FC.gd_set facts geo8 num r155 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c7 true x T hl z7 hT
/-- the page functions of the roots in this file -/
def R12 : List Nat := q144.map RI.c ++ (q145.map RI.c ++ (q146.map RI.c ++ (q147.map RI.c ++ (q148.map RI.c ++ (q149.map RI.c ++ (q150.map RI.c ++ (q151.map RI.c ++ (q152.map RI.c ++ (q153.map RI.c ++ (q154.map RI.c ++ (q155.map RI.c)))))))))))
theorem G12 : ∀ c, c ∈ R12 → FC.Gd E (20, 1, 21438725) 11 100 c := mem_app g144 (mem_app g145 (mem_app g146 (mem_app g147 (mem_app g148 (mem_app g149 (mem_app g150 (mem_app g151 (mem_app g152 (mem_app g153 (mem_app g154 (g155)))))))))))
end BookCrossing.K8.Len.N11
