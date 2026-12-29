import BookCrossing.K8.Len.N9.Cert
import BookCrossing.K8.Len.N9.S38
import BookCrossing.K8.Len.N9.S4
import BookCrossing.K8.Len.N9.S41
import BookCrossing.K8.Len.N9.S7
namespace BookCrossing.K8.Len.N9
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

def q192 : List RI := [⟨6183, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r192 : E.rootsT (s4.El true) q192 = true := by decide +kernel
theorem g192 : ∀ c, c ∈ q192.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := fun c hc => by
  obtain rfl : c = 6183 := by simpa [q192] using hc
  exact FC.gd_root (r := ⟨6183, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r192 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s4.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c4 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z4 hJ
def q193 : List RI := [⟨225, [(16, 1, 21157684)], [((16, 1, 28101436), 5)]⟩, ⟨226, [(16, 1, 21157684)], [((16, 1, 28101436), 5)]⟩, ⟨227, [(16, 1, 21157684)], [((16, 1, 28101436), 5)]⟩, ⟨603, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨957, [(16, 1, 21157684)], [((16, 1, 28101436), 5)]⟩, ⟨959, [(16, 1, 21157684)], [((16, 1, 28101436), 5)]⟩]
theorem r193 : E.rootsT (s7.El true) q193 = true := by decide +kernel
theorem g193 : ∀ c, c ∈ q193.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := FC.gd_set facts geo8 num r193 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c7 true x T hl z7 hT
def q194 : List RI := [⟨1332, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨2064, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨2066, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨2412, [(16, 1, 21157684)], [((16, 1, 28101436), 5)]⟩, ⟨2660, [(16, 1, 21157684)], [((16, 1, 28101436), 5)]⟩, ⟨2790, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r194 : E.rootsT (s7.El true) q194 = true := by decide +kernel
theorem g194 : ∀ c, c ∈ q194.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := FC.gd_set facts geo8 num r194 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c7 true x T hl z7 hT
def q195 : List RI := [⟨3146, [(16, 1, 21157684)], [((16, 1, 28101436), 5)]⟩, ⟨3519, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨4847, [(16, 1, 21157684)], [((16, 1, 28101436), 5)]⟩, ⟨4977, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨5331, [(16, 1, 21157684)], [((16, 1, 28101436), 5)]⟩, ⟨5333, [(16, 1, 21157684)], [((16, 1, 28101436), 5)]⟩]
theorem r195 : E.rootsT (s7.El true) q195 = true := by decide +kernel
theorem g195 : ∀ c, c ∈ q195.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := FC.gd_set facts geo8 num r195 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c7 true x T hl z7 hT
def q196 : List RI := [⟨5714, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r196 : E.rootsT (s7.El true) q196 = true := by decide +kernel
theorem g196 : ∀ c, c ∈ q196.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := FC.gd_set facts geo8 num r196 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c7 true x T hl z7 hT
def q197 : List RI := [⟨369, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨370, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨371, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨372, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨373, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨459, [(16, 1, 21157684)], [((16, 1, 28101436), 3)]⟩]
theorem r197 : E.rootsT (s7.El false) q197 = true := by decide +kernel
theorem g197 : ∀ c, c ∈ q197.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := FC.gd_set facts geo8 num r197 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c7 false x T hl z7 hT
def q198 : List RI := [⟨460, [(16, 1, 21157684)], [((16, 1, 28101436), 3)]⟩, ⟨1104, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨1191, [(16, 1, 21157684)], [((16, 1, 28101436), 3)]⟩, ⟨1193, [(16, 1, 21157684)], [((16, 1, 28101436), 3)]⟩, ⟨2646, [(16, 1, 21157684)], [((16, 1, 28101436), 3)]⟩, ⟨4833, [(16, 1, 21157684)], [((16, 1, 28101436), 3)]⟩]
theorem r198 : E.rootsT (s7.El false) q198 = true := by decide +kernel
theorem g198 : ∀ c, c ∈ q198.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := FC.gd_set facts geo8 num r198 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c7 false x T hl z7 hT
def q199 : List RI := [⟨5478, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨5565, [(16, 1, 21157684)], [((16, 1, 28101436), 3)]⟩, ⟨5566, [(16, 1, 21157684)], [((16, 1, 28101436), 3)]⟩, ⟨5567, [(16, 1, 21157684)], [((16, 1, 28101436), 3)]⟩, ⟨5572, [(16, 1, 21157684)], [((16, 1, 28101436), 3)]⟩, ⟨5573, [(16, 1, 21157684)], [((16, 1, 28101436), 3)]⟩]
theorem r199 : E.rootsT (s7.El false) q199 = true := by decide +kernel
theorem g199 : ∀ c, c ∈ q199.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := FC.gd_set facts geo8 num r199 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c7 false x T hl z7 hT
def q200 : List RI := [⟨6206, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r200 : E.rootsT (s7.El false) q200 = true := by decide +kernel
theorem g200 : ∀ c, c ∈ q200.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := FC.gd_set facts geo8 num r200 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c7 false x T hl z7 hT
def q201 : List RI := [⟨282, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨2469, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r201 : E.rootsT (s41.El false) q201 = true := by decide +kernel
theorem g201 : ∀ c, c ∈ q201.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := FC.gd_set facts geo8 num r201 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c41 false x T hl z41 hT
def q202 : List RI := [⟨1062, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨1063, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r202 : E.rootsT (s41.El true) q202 = true := by decide +kernel
theorem g202 : ∀ c, c ∈ q202.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := FC.gd_set facts geo8 num r202 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c41 true x T hl z41 hT
def q203 : List RI := [⟨284, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r203 : E.rootsT (s38.El false) q203 = true := by decide +kernel
theorem g203 : ∀ c, c ∈ q203.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := fun c hc => by
  obtain rfl : c = 284 := by simpa [q203] using hc
  exact FC.gd_root (r := ⟨284, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r203 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s38.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c38 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z38 hJ
/-- the page functions of the roots in this file -/
def R16 : List Nat := q192.map RI.c ++ (q193.map RI.c ++ (q194.map RI.c ++ (q195.map RI.c ++ (q196.map RI.c ++ (q197.map RI.c ++ (q198.map RI.c ++ (q199.map RI.c ++ (q200.map RI.c ++ (q201.map RI.c ++ (q202.map RI.c ++ (q203.map RI.c)))))))))))
theorem G16 : ∀ c, c ∈ R16 → FC.Gd E (16, 1, 21157684) 9 61 c := mem_app g192 (mem_app g193 (mem_app g194 (mem_app g195 (mem_app g196 (mem_app g197 (mem_app g198 (mem_app g199 (mem_app g200 (mem_app g201 (mem_app g202 (g203)))))))))))
end BookCrossing.K8.Len.N9
