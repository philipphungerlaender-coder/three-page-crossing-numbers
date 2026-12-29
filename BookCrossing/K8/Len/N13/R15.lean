import BookCrossing.K8.Len.N13.Cert
import BookCrossing.K8.Len.N13.S12
import BookCrossing.K8.Len.N13.S18
import BookCrossing.K8.Len.N13.S20
import BookCrossing.K8.Len.N13.S22
import BookCrossing.K8.Len.N13.S39
import BookCrossing.K8.Len.N13.S42
namespace BookCrossing.K8.Len.N13
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

def q180 : List RI := [⟨2133, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨2134, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨2135, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨2137, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨3591, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨3593, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r180 : E.rootsT (s12.El true) q180 = true := by decide +kernel
theorem g180 : ∀ c, c ∈ q180.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := FC.gd_set facts geo8 num r180 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c12 true x T hl z12 hT
def q181 : List RI := [⟨4320, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨4321, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨4322, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨4324, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨4338, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨6511, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r181 : E.rootsT (s12.El true) q181 = true := by decide +kernel
theorem g181 : ∀ c, c ∈ q181.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := FC.gd_set facts geo8 num r181 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c12 true x T hl z12 hT
def q182 : List RI := [⟨157, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨159, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨160, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨646, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨2346, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨2347, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r182 : E.rootsT (s12.El false) q182 = true := by decide +kernel
theorem g182 : ∀ c, c ∈ q182.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := FC.gd_set facts geo8 num r182 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c12 false x T hl z12 hT
def q183 : List RI := [⟨3075, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨3076, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨3077, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨4531, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨4533, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨4534, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r183 : E.rootsT (s12.El false) q183 = true := by decide +kernel
theorem g183 : ∀ c, c ∈ q183.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := FC.gd_set facts geo8 num r183 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c12 false x T hl z12 hT
def q184 : List RI := [⟨51, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨52, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨53, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r184 : E.rootsT (s18.El false) q184 = true := by decide +kernel
theorem g184 : ∀ c, c ∈ q184.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := FC.gd_set facts geo8 num r184 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c18 false x T hl z18 hT
def q185 : List RI := [⟨2025, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨4212, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨6399, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r185 : E.rootsT (s18.El true) q185 = true := by decide +kernel
theorem g185 : ∀ c, c ∈ q185.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := FC.gd_set facts geo8 num r185 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c18 true x T hl z18 hT
def q186 : List RI := [⟨82, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨2269, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨4456, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r186 : E.rootsT (s39.El false) q186 = true := by decide +kernel
theorem g186 : ∀ c, c ∈ q186.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := FC.gd_set facts geo8 num r186 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c39 false x T hl z39 hT
def q187 : List RI := [⟨2214, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨2215, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨2216, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r187 : E.rootsT (s39.El true) q187 = true := by decide +kernel
theorem g187 : ∀ c, c ∈ q187.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := FC.gd_set facts geo8 num r187 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c39 true x T hl z39 hT
def q188 : List RI := [⟨107, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r188 : E.rootsT (s42.El false) q188 = true := by decide +kernel
theorem g188 : ∀ c, c ∈ q188.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := FC.gd_set facts geo8 num r188 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c42 false x T hl z42 hT
def q189 : List RI := [⟨6345, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r189 : E.rootsT (s42.El true) q189 = true := by decide +kernel
theorem g189 : ∀ c, c ∈ q189.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := FC.gd_set facts geo8 num r189 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c42 true x T hl z42 hT
def q190 : List RI := [⟨108, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r190 : E.rootsT (s22.El false) q190 = true := by decide +kernel
theorem g190 : ∀ c, c ∈ q190.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := FC.gd_set facts geo8 num r190 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c22 false x T hl z22 hT
def q191 : List RI := [⟨117, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨119, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r191 : E.rootsT (s20.El false) q191 = true := by decide +kernel
theorem g191 : ∀ c, c ∈ q191.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := FC.gd_set facts geo8 num r191 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c20 false x T hl z20 hT
/-- the page functions of the roots in this file -/
def R15 : List Nat := q180.map RI.c ++ (q181.map RI.c ++ (q182.map RI.c ++ (q183.map RI.c ++ (q184.map RI.c ++ (q185.map RI.c ++ (q186.map RI.c ++ (q187.map RI.c ++ (q188.map RI.c ++ (q189.map RI.c ++ (q190.map RI.c ++ (q191.map RI.c)))))))))))
theorem G15 : ∀ c, c ∈ R15 → FC.Gd E (24, 1, 22871629) 13 149 c := mem_app g180 (mem_app g181 (mem_app g182 (mem_app g183 (mem_app g184 (mem_app g185 (mem_app g186 (mem_app g187 (mem_app g188 (mem_app g189 (mem_app g190 (g191)))))))))))
end BookCrossing.K8.Len.N13
