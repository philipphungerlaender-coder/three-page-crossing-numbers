import BookCrossing.K8.Len.N10.Cert
import BookCrossing.K8.Len.N10.S5
import BookCrossing.K8.Len.N10.S6
namespace BookCrossing.K8.Len.N10
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

def q144 : List RI := [⟨2954, [(18, 1, 21608641)], [((18, 1, 26677905), 7)]⟩, ⟨3927, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨4167, [(18, 1, 21608641)], [((18, 1, 26677905), 4)]⟩, ⟨4389, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨4390, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨4391, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩]
theorem r144 : E.rootsT (s5.El false) q144 = true := by decide +kernel
theorem g144 : ∀ c, c ∈ q144.map RI.c → FC.Gd E (18, 1, 21608641) 10 79 c := FC.gd_set facts geo8 num r144 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c5 false x T hl z5 hT
def q145 : List RI := [⟨6354, [(18, 1, 21608641)], [((18, 1, 26677905), 4)]⟩]
theorem r145 : E.rootsT (s5.El false) q145 = true := by decide +kernel
theorem g145 : ∀ c, c ∈ q145.map RI.c → FC.Gd E (18, 1, 21608641) 10 79 c := FC.gd_set facts geo8 num r145 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c5 false x T hl z5 hT
def q146 : List RI := [⟨348, [(18, 1, 21608641)], [((18, 1, 26677905), 4)]⟩, ⟨349, [(18, 1, 21608641)], [((18, 1, 26677905), 4)]⟩, ⟨350, [(18, 1, 21608641)], [((18, 1, 26677905), 4)]⟩, ⟨972, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨973, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨1068, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩]
theorem r146 : E.rootsT (s5.El true) q146 = true := by decide +kernel
theorem g146 : ∀ c, c ∈ q146.map RI.c → FC.Gd E (18, 1, 21608641) 10 79 c := FC.gd_set facts geo8 num r146 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c5 true x T hl z5 hT
def q147 : List RI := [⟨1069, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨1071, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨1703, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨3159, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨3177, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨3258, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩]
theorem r147 : E.rootsT (s5.El true) q147 = true := by decide +kernel
theorem g147 : ∀ c, c ∈ q147.map RI.c → FC.Gd E (18, 1, 21608641) 10 79 c := FC.gd_set facts geo8 num r147 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c5 true x T hl z5 hT
def q148 : List RI := [⟨3890, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨4702, [(18, 1, 21608641)], [((18, 1, 26677905), 1)]⟩, ⟨5346, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨5445, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨6075, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨6076, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩]
theorem r148 : E.rootsT (s5.El true) q148 = true := by decide +kernel
theorem g148 : ∀ c, c ∈ q148.map RI.c → FC.Gd E (18, 1, 21608641) 10 79 c := FC.gd_set facts geo8 num r148 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c5 true x T hl z5 hT
def q149 : List RI := [⟨6077, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩]
theorem r149 : E.rootsT (s5.El true) q149 = true := by decide +kernel
theorem g149 : ∀ c, c ∈ q149.map RI.c → FC.Gd E (18, 1, 21608641) 10 79 c := FC.gd_set facts geo8 num r149 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c5 true x T hl z5 hT
def q150 : List RI := [⟨27, [(18, 1, 21608641)], [((18, 1, 26677905), 7)]⟩, ⟨28, [(18, 1, 21608641)], [((18, 1, 26677905), 7)]⟩, ⟨29, [(18, 1, 21608641)], [((18, 1, 26677905), 7)]⟩, ⟨35, [(18, 1, 21608641)], [((18, 1, 26677905), 7)]⟩, ⟨811, [(18, 1, 21608641)], [((18, 1, 26677905), 6)]⟩, ⟨2214, [(18, 1, 21608641)], [((18, 1, 26677905), 7)]⟩]
theorem r150 : E.rootsT (s6.El true) q150 = true := by decide +kernel
theorem g150 : ∀ c, c ∈ q150.map RI.c → FC.Gd E (18, 1, 21608641) 10 79 c := FC.gd_set facts geo8 num r150 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c6 true x T hl z6 hT
def q151 : List RI := [⟨2215, [(18, 1, 21608641)], [((18, 1, 26677905), 7)]⟩, ⟨2216, [(18, 1, 21608641)], [((18, 1, 26677905), 7)]⟩, ⟨2222, [(18, 1, 21608641)], [((18, 1, 26677905), 7)]⟩, ⟨2943, [(18, 1, 21608641)], [((18, 1, 26677905), 7)]⟩, ⟨2997, [(18, 1, 21608641)], [((18, 1, 26677905), 6)]⟩, ⟨2998, [(18, 1, 21608641)], [((18, 1, 26677905), 6)]⟩]
theorem r151 : E.rootsT (s6.El true) q151 = true := by decide +kernel
theorem g151 : ∀ c, c ∈ q151.map RI.c → FC.Gd E (18, 1, 21608641) 10 79 c := FC.gd_set facts geo8 num r151 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c6 true x T hl z6 hT
def q152 : List RI := [⟨4386, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨4402, [(18, 1, 21608641)], [((18, 1, 26677905), 7)]⟩, ⟨4404, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨4405, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨4412, [(18, 1, 21608641)], [((18, 1, 26677905), 7)]⟩, ⟨5185, [(18, 1, 21608641)], [((18, 1, 26677905), 6)]⟩]
theorem r152 : E.rootsT (s6.El true) q152 = true := by decide +kernel
theorem g152 : ∀ c, c ∈ q152.map RI.c → FC.Gd E (18, 1, 21608641) 10 79 c := FC.gd_set facts geo8 num r152 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c6 true x T hl z6 hT
def q153 : List RI := [⟨31, [(18, 1, 21608641)], [((18, 1, 26677905), 2)]⟩, ⟨81, [(18, 1, 21608641)], [((18, 1, 26677905), 1)]⟩, ⟨82, [(18, 1, 21608641)], [((18, 1, 26677905), 1)]⟩, ⟨85, [(18, 1, 21608641)], [((18, 1, 26677905), 1)]⟩, ⟨812, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨974, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩]
theorem r153 : E.rootsT (s6.El false) q153 = true := by decide +kernel
theorem g153 : ∀ c, c ∈ q153.map RI.c → FC.Gd E (18, 1, 21608641) 10 79 c := FC.gd_set facts geo8 num r153 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c6 false x T hl z6 hT
def q154 : List RI := [⟨2217, [(18, 1, 21608641)], [((18, 1, 26677905), 2)]⟩, ⟨2218, [(18, 1, 21608641)], [((18, 1, 26677905), 2)]⟩, ⟨2219, [(18, 1, 21608641)], [((18, 1, 26677905), 2)]⟩, ⟨2268, [(18, 1, 21608641)], [((18, 1, 26677905), 1)]⟩, ⟨2269, [(18, 1, 21608641)], [((18, 1, 26677905), 1)]⟩, ⟨2270, [(18, 1, 21608641)], [((18, 1, 26677905), 1)]⟩]
theorem r154 : E.rootsT (s6.El false) q154 = true := by decide +kernel
theorem g154 : ∀ c, c ∈ q154.map RI.c → FC.Gd E (18, 1, 21608641) 10 79 c := FC.gd_set facts geo8 num r154 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c6 false x T hl z6 hT
def q155 : List RI := [⟨2999, [(18, 1, 21608641)], [((18, 1, 26677905), 0)]⟩, ⟨4455, [(18, 1, 21608641)], [((18, 1, 26677905), 1)]⟩, ⟨4456, [(18, 1, 21608641)], [((18, 1, 26677905), 1)]⟩, ⟨4700, [(18, 1, 21608641)], [((18, 1, 26677905), 1)]⟩, ⟨5913, [(18, 1, 21608641)], [((18, 1, 26677905), 1)]⟩, ⟨5914, [(18, 1, 21608641)], [((18, 1, 26677905), 1)]⟩]
theorem r155 : E.rootsT (s6.El false) q155 = true := by decide +kernel
theorem g155 : ∀ c, c ∈ q155.map RI.c → FC.Gd E (18, 1, 21608641) 10 79 c := FC.gd_set facts geo8 num r155 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c6 false x T hl z6 hT
/-- the page functions of the roots in this file -/
def R12 : List Nat := q144.map RI.c ++ (q145.map RI.c ++ (q146.map RI.c ++ (q147.map RI.c ++ (q148.map RI.c ++ (q149.map RI.c ++ (q150.map RI.c ++ (q151.map RI.c ++ (q152.map RI.c ++ (q153.map RI.c ++ (q154.map RI.c ++ (q155.map RI.c)))))))))))
theorem G12 : ∀ c, c ∈ R12 → FC.Gd E (18, 1, 21608641) 10 79 c := mem_app g144 (mem_app g145 (mem_app g146 (mem_app g147 (mem_app g148 (mem_app g149 (mem_app g150 (mem_app g151 (mem_app g152 (mem_app g153 (mem_app g154 (g155)))))))))))
end BookCrossing.K8.Len.N10
