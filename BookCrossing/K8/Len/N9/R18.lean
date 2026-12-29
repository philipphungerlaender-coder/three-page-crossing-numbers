import BookCrossing.K8.Len.N9.Cert
import BookCrossing.K8.Len.N9.S17
import BookCrossing.K8.Len.N9.S18
import BookCrossing.K8.Len.N9.S26
import BookCrossing.K8.Len.N9.S28
import BookCrossing.K8.Len.N9.S29
namespace BookCrossing.K8.Len.N9
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

def q216 : List RI := [⟨374, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨375, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨376, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨396, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨2583, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨2590, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r216 : E.rootsT (s17.El false) q216 = true := by decide +kernel
theorem g216 : ∀ c, c ∈ q216.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := FC.gd_set facts geo8 num r216 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c17 false x T hl z17 hT
def q217 : List RI := [⟨4770, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨4776, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨4777, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r217 : E.rootsT (s17.El false) q217 = true := by decide +kernel
theorem g217 : ∀ c, c ∈ q217.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := FC.gd_set facts geo8 num r217 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c17 false x T hl z17 hT
def q218 : List RI := [⟨685, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨686, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨2061, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨2144, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨4248, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨4330, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r218 : E.rootsT (s17.El true) q218 = true := by decide +kernel
theorem g218 : ∀ c, c ∈ q218.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := FC.gd_set facts geo8 num r218 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c17 true x T hl z17 hT
def q219 : List RI := [⟨4331, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨5706, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r219 : E.rootsT (s17.El true) q219 = true := by decide +kernel
theorem g219 : ∀ c, c ∈ q219.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := FC.gd_set facts geo8 num r219 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c17 true x T hl z17 hT
def q220 : List RI := [⟨402, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r220 : E.rootsT (s28.El false) q220 = true := by decide +kernel
theorem g220 : ∀ c, c ∈ q220.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := fun c hc => by
  obtain rfl : c = 402 := by simpa [q220] using hc
  exact FC.gd_root (r := ⟨402, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r220 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s28.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c28 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z28 hJ
def q221 : List RI := [⟨2142, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r221 : E.rootsT (s28.El true) q221 = true := by decide +kernel
theorem g221 : ∀ c, c ∈ q221.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := fun c hc => by
  obtain rfl : c = 2142 := by simpa [q221] using hc
  exact FC.gd_root (r := ⟨2142, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r221 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s28.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c28 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z28 hJ
def q222 : List RI := [⟨403, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r222 : E.rootsT (s18.El false) q222 = true := by decide +kernel
theorem g222 : ∀ c, c ∈ q222.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := fun c hc => by
  obtain rfl : c = 403 := by simpa [q222] using hc
  exact FC.gd_root (r := ⟨403, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r222 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s18.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c18 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z18 hJ
def q223 : List RI := [⟨4329, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r223 : E.rootsT (s18.El true) q223 = true := by decide +kernel
theorem g223 : ∀ c, c ∈ q223.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := fun c hc => by
  obtain rfl : c = 4329 := by simpa [q223] using hc
  exact FC.gd_root (r := ⟨4329, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r223 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s18.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c18 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z18 hJ
def q224 : List RI := [⟨484, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r224 : E.rootsT (s29.El false) q224 = true := by decide +kernel
theorem g224 : ∀ c, c ∈ q224.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := FC.gd_set facts geo8 num r224 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c29 false x T hl z29 hT
def q225 : List RI := [⟨4356, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r225 : E.rootsT (s29.El true) q225 = true := by decide +kernel
theorem g225 : ∀ c, c ∈ q225.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := FC.gd_set facts geo8 num r225 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c29 true x T hl z29 hT
def q226 : List RI := [⟨1821, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨4008, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r226 : E.rootsT (s26.El true) q226 = true := by decide +kernel
theorem g226 : ∀ c, c ∈ q226.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := FC.gd_set facts geo8 num r226 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c26 true x T hl z26 hT
def q227 : List RI := [⟨1095, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨1096, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r227 : E.rootsT (s26.El false) q227 = true := by decide +kernel
theorem g227 : ∀ c, c ∈ q227.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := FC.gd_set facts geo8 num r227 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c26 false x T hl z26 hT
/-- the page functions of the roots in this file -/
def R18 : List Nat := q216.map RI.c ++ (q217.map RI.c ++ (q218.map RI.c ++ (q219.map RI.c ++ (q220.map RI.c ++ (q221.map RI.c ++ (q222.map RI.c ++ (q223.map RI.c ++ (q224.map RI.c ++ (q225.map RI.c ++ (q226.map RI.c ++ (q227.map RI.c)))))))))))
theorem G18 : ∀ c, c ∈ R18 → FC.Gd E (16, 1, 21157684) 9 61 c := mem_app g216 (mem_app g217 (mem_app g218 (mem_app g219 (mem_app g220 (mem_app g221 (mem_app g222 (mem_app g223 (mem_app g224 (mem_app g225 (mem_app g226 (g227)))))))))))
end BookCrossing.K8.Len.N9
