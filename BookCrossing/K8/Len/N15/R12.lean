import BookCrossing.K8.Len.N15.Cert
import BookCrossing.K8.Len.N15.S20
namespace BookCrossing.K8.Len.N15
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

def q144 : List RI := [⟨5409, [(28, 1, 85094037)], []⟩, ⟨5511, [(28, 1, 85094037)], []⟩, ⟨5517, [(28, 1, 85094037)], []⟩, ⟨5535, [(28, 1, 85094037)], []⟩, ⟨5538, [(28, 1, 85094037)], []⟩]
theorem r144 : E.rootsT (fun _ => []) q144 = true := by decide +kernel
theorem g144 : ∀ c, c ∈ q144.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := FC.gd_dead facts geo8 num r144 (by decide +kernel)
def q145 : List RI := [⟨5544, [(28, 1, 85094037)], []⟩, ⟨5592, [(28, 1, 85094037)], []⟩, ⟨5598, [(28, 1, 85094037)], []⟩, ⟨5616, [(28, 1, 85094037)], []⟩, ⟨5619, [(28, 1, 85094037)], []⟩]
theorem r145 : E.rootsT (fun _ => []) q145 = true := by decide +kernel
theorem g145 : ∀ c, c ∈ q145.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := FC.gd_dead facts geo8 num r145 (by decide +kernel)
def q146 : List RI := [⟨5625, [(28, 1, 85094037)], []⟩, ⟨5652, [(28, 1, 85094037)], []⟩, ⟨5670, [(28, 1, 85094037)], []⟩, ⟨5673, [(28, 1, 85094037)], []⟩, ⟨5679, [(28, 1, 85094037)], []⟩]
theorem r146 : E.rootsT (fun _ => []) q146 = true := by decide +kernel
theorem g146 : ∀ c, c ∈ q146.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := FC.gd_dead facts geo8 num r146 (by decide +kernel)
def q147 : List RI := [⟨5733, [(28, 1, 85094037)], []⟩, ⟨5760, [(28, 1, 85094037)], []⟩, ⟨5778, [(28, 1, 85094037)], []⟩, ⟨5787, [(28, 1, 85094037)], []⟩, ⟨5814, [(28, 1, 85094037)], []⟩]
theorem r147 : E.rootsT (fun _ => []) q147 = true := by decide +kernel
theorem g147 : ∀ c, c ∈ q147.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := FC.gd_dead facts geo8 num r147 (by decide +kernel)
def q148 : List RI := [⟨5859, [(28, 1, 85094037)], []⟩, ⟨5922, [(28, 1, 85094037)], []⟩, ⟨6021, [(28, 1, 85094037)], []⟩, ⟨6084, [(28, 1, 85094037)], []⟩, ⟨6102, [(28, 1, 85094037)], []⟩]
theorem r148 : E.rootsT (fun _ => []) q148 = true := by decide +kernel
theorem g148 : ∀ c, c ∈ q148.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := FC.gd_dead facts geo8 num r148 (by decide +kernel)
def q149 : List RI := [⟨6111, [(28, 1, 85094037)], []⟩, ⟨6165, [(28, 1, 85094037)], []⟩, ⟨6264, [(28, 1, 85094037)], []⟩]
theorem r149 : E.rootsT (fun _ => []) q149 = true := by decide +kernel
theorem g149 : ∀ c, c ∈ q149.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := FC.gd_dead facts geo8 num r149 (by decide +kernel)
def q150 : List RI := [⟨1089, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨1818, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨1819, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨1820, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨3276, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r150 : E.rootsT (s20.El true) q150 = true := by decide +kernel
theorem g150 : ∀ c, c ∈ q150.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := FC.gd_set facts geo8 num r150 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c20 true x T hl z20 hT
def q151 : List RI := [⟨3277, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨3278, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨4005, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨4734, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨5464, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r151 : E.rootsT (s20.El true) q151 = true := by decide +kernel
theorem g151 : ∀ c, c ∈ q151.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := FC.gd_set facts geo8 num r151 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c20 true x T hl z20 hT
def q152 : List RI := [⟨5465, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r152 : E.rootsT (s20.El true) q152 = true := by decide +kernel
theorem g152 : ∀ c, c ∈ q152.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := FC.gd_set facts geo8 num r152 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c20 true x T hl z20 hT
def q153 : List RI := [⟨360, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨362, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨363, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨364, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨366, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r153 : E.rootsT (s20.El false) q153 = true := by decide +kernel
theorem g153 : ∀ c, c ∈ q153.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := FC.gd_set facts geo8 num r153 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c20 false x T hl z20 hT
def q154 : List RI := [⟨367, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨2551, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨2552, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨2553, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨4738, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r154 : E.rootsT (s20.El false) q154 = true := by decide +kernel
theorem g154 : ∀ c, c ∈ q154.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := FC.gd_set facts geo8 num r154 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c20 false x T hl z20 hT
def q155 : List RI := [⟨4739, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r155 : E.rootsT (s20.El false) q155 = true := by decide +kernel
theorem g155 : ∀ c, c ∈ q155.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := FC.gd_set facts geo8 num r155 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c20 false x T hl z20 hT
/-- the page functions of the roots in this file -/
def R12 : List Nat := q144.map RI.c ++ (q145.map RI.c ++ (q146.map RI.c ++ (q147.map RI.c ++ (q148.map RI.c ++ (q149.map RI.c ++ (q150.map RI.c ++ (q151.map RI.c ++ (q152.map RI.c ++ (q153.map RI.c ++ (q154.map RI.c ++ (q155.map RI.c)))))))))))
theorem G12 : ∀ c, c ∈ R12 → FC.Gd E (28, 1, 83880993) 15 208 c := mem_app g144 (mem_app g145 (mem_app g146 (mem_app g147 (mem_app g148 (mem_app g149 (mem_app g150 (mem_app g151 (mem_app g152 (mem_app g153 (mem_app g154 (g155)))))))))))
end BookCrossing.K8.Len.N15
