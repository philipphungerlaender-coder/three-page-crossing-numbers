import BookCrossing.K8.Len.N12.Cert
import BookCrossing.K8.Len.N12.S1
namespace BookCrossing.K8.Len.N12
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

def q240 : List RI := [⟨4726, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩, ⟨4942, [(22, 1, 94284472)], [((22, 1, 107732024), 4)]⟩, ⟨5211, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩, ⟨5212, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩]
theorem r240 : E.rootsT (s1.El true) q240 = true := by decide +kernel
theorem g240 : ∀ c, c ∈ q240.map RI.c → FC.Gd E (22, 1, 94284472) 12 123 c := FC.gd_set facts geo8 num r240 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c1 true x T hl z1 hT
def q241 : List RI := [⟨5213, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩, ⟨5454, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩, ⟨5460, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩, ⟨5462, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩]
theorem r241 : E.rootsT (s1.El true) q241 = true := by decide +kernel
theorem g241 : ∀ c, c ∈ q241.map RI.c → FC.Gd E (22, 1, 94284472) 12 123 c := FC.gd_set facts geo8 num r241 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c1 true x T hl z1 hT
def q242 : List RI := [⟨5697, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩, ⟨5698, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩, ⟨5940, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩, ⟨5941, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩]
theorem r242 : E.rootsT (s1.El true) q242 = true := by decide +kernel
theorem g242 : ∀ c, c ∈ q242.map RI.c → FC.Gd E (22, 1, 94284472) 12 123 c := FC.gd_set facts geo8 num r242 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c1 true x T hl z1 hT
def q243 : List RI := [⟨6101, [(22, 1, 94284472)], [((22, 1, 107732024), 3)]⟩, ⟨6184, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩, ⟨6185, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩, ⟨6186, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩]
theorem r243 : E.rootsT (s1.El true) q243 = true := by decide +kernel
theorem g243 : ∀ c, c ∈ q243.map RI.c → FC.Gd E (22, 1, 94284472) 12 123 c := FC.gd_set facts geo8 num r243 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c1 true x T hl z1 hT
def q244 : List RI := [⟨6187, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩, ⟨6188, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩, ⟨6191, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩, ⟨6446, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩]
theorem r244 : E.rootsT (s1.El true) q244 = true := by decide +kernel
theorem g244 : ∀ c, c ∈ q244.map RI.c → FC.Gd E (22, 1, 94284472) 12 123 c := FC.gd_set facts geo8 num r244 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c1 true x T hl z1 hT
def q245 : List RI := [⟨111, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩, ⟨113, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩, ⟨115, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩, ⟨116, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩]
theorem r245 : E.rootsT (s1.El false) q245 = true := by decide +kernel
theorem g245 : ∀ c, c ∈ q245.map RI.c → FC.Gd E (22, 1, 94284472) 12 123 c := FC.gd_set facts geo8 num r245 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c1 false x T hl z1 hT
def q246 : List RI := [⟨120, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩, ⟨122, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩, ⟨123, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩, ⟨124, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩]
theorem r246 : E.rootsT (s1.El false) q246 = true := by decide +kernel
theorem g246 : ∀ c, c ∈ q246.map RI.c → FC.Gd E (22, 1, 94284472) 12 123 c := FC.gd_set facts geo8 num r246 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c1 false x T hl z1 hT
def q247 : List RI := [⟨130, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩, ⟨131, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩, ⟨854, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩, ⟨1580, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩]
theorem r247 : E.rootsT (s1.El false) q247 = true := by decide +kernel
theorem g247 : ∀ c, c ∈ q247.map RI.c → FC.Gd E (22, 1, 94284472) 12 123 c := FC.gd_set facts geo8 num r247 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c1 false x T hl z1 hT
def q248 : List RI := [⟨2234, [(22, 1, 94284472)], [((22, 1, 107732024), 4)]⟩, ⟨2297, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩, ⟨2300, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩, ⟨2303, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩]
theorem r248 : E.rootsT (s1.El false) q248 = true := by decide +kernel
theorem g248 : ∀ c, c ∈ q248.map RI.c → FC.Gd E (22, 1, 94284472) 12 123 c := FC.gd_set facts geo8 num r248 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c1 false x T hl z1 hT
def q249 : List RI := [⟨2306, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩, ⟨2307, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩, ⟨2310, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩, ⟨2311, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩]
theorem r249 : E.rootsT (s1.El false) q249 = true := by decide +kernel
theorem g249 : ∀ c, c ∈ q249.map RI.c → FC.Gd E (22, 1, 94284472) 12 123 c := FC.gd_set facts geo8 num r249 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c1 false x T hl z1 hT
def q250 : List RI := [⟨2312, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩, ⟨2318, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩, ⟨3041, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩, ⟨4143, [(22, 1, 94284472)], [((22, 1, 107732024), 5)]⟩]
theorem r250 : E.rootsT (s1.El false) q250 = true := by decide +kernel
theorem g250 : ∀ c, c ∈ q250.map RI.c → FC.Gd E (22, 1, 94284472) 12 123 c := FC.gd_set facts geo8 num r250 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c1 false x T hl z1 hT
def q251 : List RI := [⟨4145, [(22, 1, 94284472)], [((22, 1, 107732024), 5)]⟩, ⟨4487, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩, ⟨4494, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩, ⟨4497, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩]
theorem r251 : E.rootsT (s1.El false) q251 = true := by decide +kernel
theorem g251 : ∀ c, c ∈ q251.map RI.c → FC.Gd E (22, 1, 94284472) 12 123 c := FC.gd_set facts geo8 num r251 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c1 false x T hl z1 hT
/-- the page functions of the roots in this file -/
def R20 : List Nat := q240.map RI.c ++ (q241.map RI.c ++ (q242.map RI.c ++ (q243.map RI.c ++ (q244.map RI.c ++ (q245.map RI.c ++ (q246.map RI.c ++ (q247.map RI.c ++ (q248.map RI.c ++ (q249.map RI.c ++ (q250.map RI.c ++ (q251.map RI.c)))))))))))
theorem G20 : ∀ c, c ∈ R20 → FC.Gd E (22, 1, 94284472) 12 123 c := mem_app g240 (mem_app g241 (mem_app g242 (mem_app g243 (mem_app g244 (mem_app g245 (mem_app g246 (mem_app g247 (mem_app g248 (mem_app g249 (mem_app g250 (g251)))))))))))
end BookCrossing.K8.Len.N12
