import BookCrossing.K8.Len.N11.Cert
import BookCrossing.K8.Len.N11.S16
import BookCrossing.K8.Len.N11.S17
import BookCrossing.K8.Len.N11.S20
import BookCrossing.K8.Len.N11.S4
import BookCrossing.K8.Len.N11.S6
namespace BookCrossing.K8.Len.N11
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

def q192 : List RI := [⟨6183, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩]
theorem r192 : E.rootsT (s4.El true) q192 = true := by decide +kernel
theorem g192 : ∀ c, c ∈ q192.map RI.c → FC.Gd E (20, 1, 21438725) 11 100 c := fun c hc => by
  obtain rfl : c = 6183 := by simpa [q192] using hc
  exact FC.gd_root (r := ⟨6183, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r192 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s4.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c4 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z4 hJ
def q193 : List RI := [⟨160, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩]
theorem r193 : E.rootsT (s16.El false) q193 = true := by decide +kernel
theorem g193 : ∀ c, c ∈ q193.map RI.c → FC.Gd E (20, 1, 21438725) 11 100 c := FC.gd_set facts geo8 num r193 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c16 false x T hl z16 hT
def q194 : List RI := [⟨4320, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩]
theorem r194 : E.rootsT (s16.El true) q194 = true := by decide +kernel
theorem g194 : ∀ c, c ∈ q194.map RI.c → FC.Gd E (20, 1, 21438725) 11 100 c := FC.gd_set facts geo8 num r194 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c16 true x T hl z16 hT
def q195 : List RI := [⟨603, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨606, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨608, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨1332, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨2064, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨2066, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩]
theorem r195 : E.rootsT (s6.El true) q195 = true := by decide +kernel
theorem g195 : ∀ c, c ∈ q195.map RI.c → FC.Gd E (20, 1, 21438725) 11 100 c := FC.gd_set facts geo8 num r195 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c6 true x T hl z6 hT
def q196 : List RI := [⟨2793, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨3522, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨4089, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨4326, [(20, 1, 21438725)], [((20, 1, 25980112), 4)]⟩, ⟨4327, [(20, 1, 21438725)], [((20, 1, 25980112), 4)]⟩, ⟨4328, [(20, 1, 21438725)], [((20, 1, 25980112), 4)]⟩]
theorem r196 : E.rootsT (s6.El true) q196 = true := by decide +kernel
theorem g196 : ∀ c, c ∈ q196.map RI.c → FC.Gd E (20, 1, 21438725) 11 100 c := FC.gd_set facts geo8 num r196 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c6 true x T hl z6 hT
def q197 : List RI := [⟨4977, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨4980, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨5706, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨5709, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩]
theorem r197 : E.rootsT (s6.El true) q197 = true := by decide +kernel
theorem g197 : ∀ c, c ∈ q197.map RI.c → FC.Gd E (20, 1, 21438725) 11 100 c := FC.gd_set facts geo8 num r197 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c6 true x T hl z6 hT
def q198 : List RI := [⟨369, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨371, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨372, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨374, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨1098, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨1099, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩]
theorem r198 : E.rootsT (s6.El false) q198 = true := by decide +kernel
theorem g198 : ∀ c, c ∈ q198.map RI.c → FC.Gd E (20, 1, 21438725) 11 100 c := FC.gd_set facts geo8 num r198 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c6 false x T hl z6 hT
def q199 : List RI := [⟨1100, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨1102, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨1103, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨1104, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨1123, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨1618, [(20, 1, 21438725)], [((20, 1, 25980112), 4)]⟩]
theorem r199 : E.rootsT (s6.El false) q199 = true := by decide +kernel
theorem g199 : ∀ c, c ∈ q199.map RI.c → FC.Gd E (20, 1, 21438725) 11 100 c := FC.gd_set facts geo8 num r199 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c6 false x T hl z6 hT
def q200 : List RI := [⟨3805, [(20, 1, 21438725)], [((20, 1, 25980112), 4)]⟩, ⟨5472, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨5478, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨5992, [(20, 1, 21438725)], [((20, 1, 25980112), 4)]⟩]
theorem r200 : E.rootsT (s6.El false) q200 = true := by decide +kernel
theorem g200 : ∀ c, c ∈ q200.map RI.c → FC.Gd E (20, 1, 21438725) 11 100 c := FC.gd_set facts geo8 num r200 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c6 false x T hl z6 hT
def q201 : List RI := [⟨1818, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨4005, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨6276, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨6278, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩]
theorem r201 : E.rootsT (s20.El true) q201 = true := by decide +kernel
theorem g201 : ∀ c, c ∈ q201.map RI.c → FC.Gd E (20, 1, 21438725) 11 100 c := FC.gd_set facts geo8 num r201 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c20 true x T hl z20 hT
def q202 : List RI := [⟨366, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨367, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨1124, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨5498, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩]
theorem r202 : E.rootsT (s20.El false) q202 = true := by decide +kernel
theorem g202 : ∀ c, c ∈ q202.map RI.c → FC.Gd E (20, 1, 21438725) 11 100 c := FC.gd_set facts geo8 num r202 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c20 false x T hl z20 hT
def q203 : List RI := [⟨768, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨770, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨2955, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨2957, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨5142, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩, ⟨5144, [(20, 1, 21438725)], [((20, 1, 25980112), 0)]⟩]
theorem r203 : E.rootsT (s17.El true) q203 = true := by decide +kernel
theorem g203 : ∀ c, c ∈ q203.map RI.c → FC.Gd E (20, 1, 21438725) 11 100 c := FC.gd_set facts geo8 num r203 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c17 true x T hl z17 hT
/-- the page functions of the roots in this file -/
def R16 : List Nat := q192.map RI.c ++ (q193.map RI.c ++ (q194.map RI.c ++ (q195.map RI.c ++ (q196.map RI.c ++ (q197.map RI.c ++ (q198.map RI.c ++ (q199.map RI.c ++ (q200.map RI.c ++ (q201.map RI.c ++ (q202.map RI.c ++ (q203.map RI.c)))))))))))
theorem G16 : ∀ c, c ∈ R16 → FC.Gd E (20, 1, 21438725) 11 100 c := mem_app g192 (mem_app g193 (mem_app g194 (mem_app g195 (mem_app g196 (mem_app g197 (mem_app g198 (mem_app g199 (mem_app g200 (mem_app g201 (mem_app g202 (g203)))))))))))
end BookCrossing.K8.Len.N11
