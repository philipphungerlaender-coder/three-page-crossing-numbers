import BookCrossing.K8.Len.N15.Cert
import BookCrossing.K8.Len.N15.S13
import BookCrossing.K8.Len.N15.S6
namespace BookCrossing.K8.Len.N15
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

def q204 : List RI := [⟨3258, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨5349, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨5350, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨5351, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨5355, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r204 : E.rootsT (s6.El false) q204 = true := by decide +kernel
theorem g204 : ∀ c, c ∈ q204.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := FC.gd_set facts geo8 num r204 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c6 false x T hl z6 hT
def q205 : List RI := [⟨5358, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨5360, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨5370, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨5445, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨5452, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r205 : E.rootsT (s6.El false) q205 = true := by decide +kernel
theorem g205 : ∀ c, c ∈ q205.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := FC.gd_set facts geo8 num r205 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c6 false x T hl z6 hT
def q206 : List RI := [⟨256, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨257, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨499, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨525, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨526, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r206 : E.rootsT (s6.El true) q206 = true := by decide +kernel
theorem g206 : ∀ c, c ∈ q206.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := FC.gd_set facts geo8 num r206 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c6 true x T hl z6 hT
def q207 : List RI := [⟨527, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨741, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨742, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨743, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨985, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r207 : E.rootsT (s6.El true) q207 = true := by decide +kernel
theorem g207 : ∀ c, c ∈ q207.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := FC.gd_set facts geo8 num r207 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c6 true x T hl z6 hT
def q208 : List RI := [⟨986, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨1958, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨2443, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨2686, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨2928, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r208 : E.rootsT (s6.El true) q208 = true := by decide +kernel
theorem g208 : ∀ c, c ∈ q208.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := FC.gd_set facts geo8 num r208 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c6 true x T hl z6 hT
def q209 : List RI := [⟨2929, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨2930, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨4172, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨4386, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨4630, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r209 : E.rootsT (s6.El true) q209 = true := by decide +kernel
theorem g209 : ∀ c, c ∈ q209.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := FC.gd_set facts geo8 num r209 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c6 true x T hl z6 hT
def q210 : List RI := [⟨4873, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨4899, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨5115, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨5116, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨5117, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r210 : E.rootsT (s6.El true) q210 = true := by decide +kernel
theorem g210 : ∀ c, c ∈ q210.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := FC.gd_set facts geo8 num r210 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c6 true x T hl z6 hT
def q211 : List RI := [⟨5359, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨6088, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r211 : E.rootsT (s6.El true) q211 = true := by decide +kernel
theorem g211 : ∀ c, c ∈ q211.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := FC.gd_set facts geo8 num r211 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c6 true x T hl z6 hT
def q212 : List RI := [⟨2133, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨2134, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨3591, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨3615, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨4320, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r212 : E.rootsT (s13.El true) q212 = true := by decide +kernel
theorem g212 : ∀ c, c ∈ q212.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := FC.gd_set facts geo8 num r212 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c13 true x T hl z13 hT
def q213 : List RI := [⟨4321, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨4322, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨4344, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨4345, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨4346, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r213 : E.rootsT (s13.El true) q213 = true := by decide +kernel
theorem g213 : ∀ c, c ∈ q213.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := FC.gd_set facts geo8 num r213 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c13 true x T hl z13 hT
def q214 : List RI := [⟨6345, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨6507, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨6508, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨6509, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r214 : E.rootsT (s13.El true) q214 = true := by decide +kernel
theorem g214 : ∀ c, c ∈ q214.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := FC.gd_set facts geo8 num r214 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c13 true x T hl z13 hT
def q215 : List RI := [⟨107, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨157, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨159, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨160, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨161, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r215 : E.rootsT (s13.El false) q215 = true := by decide +kernel
theorem g215 : ∀ c, c ∈ q215.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := FC.gd_set facts geo8 num r215 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c13 false x T hl z13 hT
/-- the page functions of the roots in this file -/
def R17 : List Nat := q204.map RI.c ++ (q205.map RI.c ++ (q206.map RI.c ++ (q207.map RI.c ++ (q208.map RI.c ++ (q209.map RI.c ++ (q210.map RI.c ++ (q211.map RI.c ++ (q212.map RI.c ++ (q213.map RI.c ++ (q214.map RI.c ++ (q215.map RI.c)))))))))))
theorem G17 : ∀ c, c ∈ R17 → FC.Gd E (28, 1, 83880993) 15 208 c := mem_app g204 (mem_app g205 (mem_app g206 (mem_app g207 (mem_app g208 (mem_app g209 (mem_app g210 (mem_app g211 (mem_app g212 (mem_app g213 (mem_app g214 (g215)))))))))))
end BookCrossing.K8.Len.N15
