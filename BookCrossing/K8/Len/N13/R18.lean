import BookCrossing.K8.Len.N13.Cert
import BookCrossing.K8.Len.N13.S13
import BookCrossing.K8.Len.N13.S14
import BookCrossing.K8.Len.N13.S21
import BookCrossing.K8.Len.N13.S29
import BookCrossing.K8.Len.N13.S35
import BookCrossing.K8.Len.N13.S36
namespace BookCrossing.K8.Len.N13
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

def q216 : List RI := [⟨375, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r216 : E.rootsT (s14.El false) q216 = true := by decide +kernel
theorem g216 : ∀ c, c ∈ q216.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := FC.gd_set facts geo8 num r216 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c14 false x T hl z14 hT
def q217 : List RI := [⟨2061, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r217 : E.rootsT (s14.El true) q217 = true := by decide +kernel
theorem g217 : ∀ c, c ∈ q217.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := FC.gd_set facts geo8 num r217 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c14 true x T hl z14 hT
def q218 : List RI := [⟨376, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r218 : E.rootsT (s13.El false) q218 = true := by decide +kernel
theorem g218 : ∀ c, c ∈ q218.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := FC.gd_set facts geo8 num r218 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c13 false x T hl z13 hT
def q219 : List RI := [⟨4248, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r219 : E.rootsT (s13.El true) q219 = true := by decide +kernel
theorem g219 : ∀ c, c ∈ q219.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := FC.gd_set facts geo8 num r219 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c13 true x T hl z13 hT
def q220 : List RI := [⟨1821, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨4008, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r220 : E.rootsT (s29.El true) q220 = true := by decide +kernel
theorem g220 : ∀ c, c ∈ q220.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := FC.gd_set facts geo8 num r220 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c29 true x T hl z29 hT
def q221 : List RI := [⟨1095, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨1096, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r221 : E.rootsT (s29.El false) q221 = true := by decide +kernel
theorem g221 : ∀ c, c ∈ q221.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := FC.gd_set facts geo8 num r221 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c29 false x T hl z29 hT
def q222 : List RI := [⟨5097, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r222 : E.rootsT (s21.El true) q222 = true := by decide +kernel
theorem g222 : ∀ c, c ∈ q222.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := FC.gd_set facts geo8 num r222 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c21 true x T hl z21 hT
def q223 : List RI := [⟨1450, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨1451, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r223 : E.rootsT (s21.El false) q223 = true := by decide +kernel
theorem g223 : ∀ c, c ∈ q223.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := FC.gd_set facts geo8 num r223 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c21 false x T hl z21 hT
def q224 : List RI := [⟨768, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r224 : E.rootsT (s35.El false) q224 = true := by decide +kernel
theorem g224 : ∀ c, c ∈ q224.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := FC.gd_set facts geo8 num r224 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c35 false x T hl z35 hT
def q225 : List RI := [⟨1056, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r225 : E.rootsT (s35.El true) q225 = true := by decide +kernel
theorem g225 : ∀ c, c ∈ q225.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := FC.gd_set facts geo8 num r225 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c35 true x T hl z35 hT
def q226 : List RI := [⟨770, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r226 : E.rootsT (s36.El false) q226 = true := by decide +kernel
theorem g226 : ∀ c, c ∈ q226.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := fun c hc => by
  obtain rfl : c = 770 := by simpa [q226] using hc
  exact FC.gd_root (r := ⟨770, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r226 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s36.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c36 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z36 hJ
def q227 : List RI := [⟨5430, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r227 : E.rootsT (s36.El true) q227 = true := by decide +kernel
theorem g227 : ∀ c, c ∈ q227.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := fun c hc => by
  obtain rfl : c = 5430 := by simpa [q227] using hc
  exact FC.gd_root (r := ⟨5430, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r227 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s36.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c36 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z36 hJ
/-- the page functions of the roots in this file -/
def R18 : List Nat := q216.map RI.c ++ (q217.map RI.c ++ (q218.map RI.c ++ (q219.map RI.c ++ (q220.map RI.c ++ (q221.map RI.c ++ (q222.map RI.c ++ (q223.map RI.c ++ (q224.map RI.c ++ (q225.map RI.c ++ (q226.map RI.c ++ (q227.map RI.c)))))))))))
theorem G18 : ∀ c, c ∈ R18 → FC.Gd E (24, 1, 22871629) 13 149 c := mem_app g216 (mem_app g217 (mem_app g218 (mem_app g219 (mem_app g220 (mem_app g221 (mem_app g222 (mem_app g223 (mem_app g224 (mem_app g225 (mem_app g226 (g227)))))))))))
end BookCrossing.K8.Len.N13
