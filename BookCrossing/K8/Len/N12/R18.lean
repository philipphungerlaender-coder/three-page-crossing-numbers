import BookCrossing.K8.Len.N12.Cert
import BookCrossing.K8.Len.N12.S5
import BookCrossing.K8.Len.N12.S9
namespace BookCrossing.K8.Len.N12
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

def q216 : List RI := [⟨6345, [(22, 1, 95506977)], []⟩]
theorem r216 : E.rootsT (fun _ => []) q216 = true := by decide +kernel
theorem g216 : ∀ c, c ∈ q216.map RI.c → FC.Gd E (22, 1, 94284472) 12 123 c := FC.gd_dead facts geo8 num r216 (by decide +kernel)
def q217 : List RI := [⟨53, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩, ⟨134, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩, ⟨720, [(22, 1, 94284472)], [((22, 1, 107732024), 3)]⟩, ⟨2178, [(22, 1, 94284472)], [((22, 1, 107732024), 3)]⟩]
theorem r217 : E.rootsT (s9.El false) q217 = true := by decide +kernel
theorem g217 : ∀ c, c ∈ q217.map RI.c → FC.Gd E (22, 1, 94284472) 12 123 c := FC.gd_set facts geo8 num r217 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c9 false x T hl z9 hT
def q218 : List RI := [⟨2240, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩, ⟨4265, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩, ⟨4365, [(22, 1, 94284472)], [((22, 1, 107732024), 3)]⟩, ⟨6452, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩]
theorem r218 : E.rootsT (s9.El false) q218 = true := by decide +kernel
theorem g218 : ∀ c, c ∈ q218.map RI.c → FC.Gd E (22, 1, 94284472) 12 123 c := FC.gd_set facts geo8 num r218 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c9 false x T hl z9 hT
def q219 : List RI := [⟨6552, [(22, 1, 94284472)], [((22, 1, 107732024), 3)]⟩]
theorem r219 : E.rootsT (s9.El false) q219 = true := by decide +kernel
theorem g219 : ∀ c, c ∈ q219.map RI.c → FC.Gd E (22, 1, 94284472) 12 123 c := FC.gd_set facts geo8 num r219 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c9 false x T hl z9 hT
def q220 : List RI := [⟨726, [(22, 1, 94284472)], [((22, 1, 107732024), 5)]⟩, ⟨727, [(22, 1, 94284472)], [((22, 1, 107732024), 5)]⟩, ⟨728, [(22, 1, 94284472)], [((22, 1, 107732024), 5)]⟩, ⟨6399, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩]
theorem r220 : E.rootsT (s9.El true) q220 = true := by decide +kernel
theorem g220 : ∀ c, c ∈ q220.map RI.c → FC.Gd E (22, 1, 94284472) 12 123 c := FC.gd_set facts geo8 num r220 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c9 true x T hl z9 hT
def q221 : List RI := [⟨6400, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩, ⟨6451, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩]
theorem r221 : E.rootsT (s9.El true) q221 = true := by decide +kernel
theorem g221 : ∀ c, c ∈ q221.map RI.c → FC.Gd E (22, 1, 94284472) 12 123 c := FC.gd_set facts geo8 num r221 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c9 true x T hl z9 hT
def q222 : List RI := [⟨12, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩, ⟨13, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩, ⟨14, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩, ⟨27, [(22, 1, 94284472)], [((22, 1, 107732024), 7)]⟩]
theorem r222 : E.rootsT (s5.El false) q222 = true := by decide +kernel
theorem g222 : ∀ c, c ∈ q222.map RI.c → FC.Gd E (22, 1, 94284472) 12 123 c := FC.gd_set facts geo8 num r222 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c5 false x T hl z5 hT
def q223 : List RI := [⟨28, [(22, 1, 94284472)], [((22, 1, 107732024), 7)]⟩, ⟨29, [(22, 1, 94284472)], [((22, 1, 107732024), 7)]⟩, ⟨35, [(22, 1, 94284472)], [((22, 1, 107732024), 7)]⟩, ⟨66, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩]
theorem r223 : E.rootsT (s5.El false) q223 = true := by decide +kernel
theorem g223 : ∀ c, c ∈ q223.map RI.c → FC.Gd E (22, 1, 94284472) 12 123 c := FC.gd_set facts geo8 num r223 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c5 false x T hl z5 hT
def q224 : List RI := [⟨71, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩, ⟨256, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩, ⟨984, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩, ⟨2216, [(22, 1, 94284472)], [((22, 1, 107732024), 7)]⟩]
theorem r224 : E.rootsT (s5.El false) q224 = true := by decide +kernel
theorem g224 : ∀ c, c ∈ q224.map RI.c → FC.Gd E (22, 1, 94284472) 12 123 c := FC.gd_set facts geo8 num r224 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c5 false x T hl z5 hT
def q225 : List RI := [⟨2225, [(22, 1, 94284472)], [((22, 1, 107732024), 7)]⟩, ⟨2253, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩, ⟨2255, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩, ⟨2258, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩]
theorem r225 : E.rootsT (s5.El false) q225 = true := by decide +kernel
theorem g225 : ∀ c, c ∈ q225.map RI.c → FC.Gd E (22, 1, 94284472) 12 123 c := FC.gd_set facts geo8 num r225 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c5 false x T hl z5 hT
def q226 : List RI := [⟨2943, [(22, 1, 94284472)], [((22, 1, 107732024), 7)]⟩, ⟨2954, [(22, 1, 94284472)], [((22, 1, 107732024), 7)]⟩, ⟨4440, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩, ⟨4442, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩]
theorem r226 : E.rootsT (s5.El false) q226 = true := by decide +kernel
theorem g226 : ∀ c, c ∈ q226.map RI.c → FC.Gd E (22, 1, 94284472) 12 123 c := FC.gd_set facts geo8 num r226 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c5 false x T hl z5 hT
def q227 : List RI := [⟨4445, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩, ⟨5359, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩, ⟨5360, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩, ⟨5835, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩]
theorem r227 : E.rootsT (s5.El false) q227 = true := by decide +kernel
theorem g227 : ∀ c, c ∈ q227.map RI.c → FC.Gd E (22, 1, 94284472) 12 123 c := FC.gd_set facts geo8 num r227 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c5 false x T hl z5 hT
/-- the page functions of the roots in this file -/
def R18 : List Nat := q216.map RI.c ++ (q217.map RI.c ++ (q218.map RI.c ++ (q219.map RI.c ++ (q220.map RI.c ++ (q221.map RI.c ++ (q222.map RI.c ++ (q223.map RI.c ++ (q224.map RI.c ++ (q225.map RI.c ++ (q226.map RI.c ++ (q227.map RI.c)))))))))))
theorem G18 : ∀ c, c ∈ R18 → FC.Gd E (22, 1, 94284472) 12 123 c := mem_app g216 (mem_app g217 (mem_app g218 (mem_app g219 (mem_app g220 (mem_app g221 (mem_app g222 (mem_app g223 (mem_app g224 (mem_app g225 (mem_app g226 (g227)))))))))))
end BookCrossing.K8.Len.N12
