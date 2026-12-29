import BookCrossing.K8.Len.N14.Cert
import BookCrossing.K8.Len.N14.S1
import BookCrossing.K8.Len.N14.S10
import BookCrossing.K8.Len.N14.S11
import BookCrossing.K8.Len.N14.S14
import BookCrossing.K8.Len.N14.S18
import BookCrossing.K8.Len.N14.S19
import BookCrossing.K8.Len.N14.S3
namespace BookCrossing.K8.Len.N14
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

def q216 : List RI := [⟨4330, [(26, 1, 94461600)], [((26, 1, 109204983), 1)]⟩, ⟨4331, [(26, 1, 94461600)], [((26, 1, 109204983), 1)]⟩, ⟨4482, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩, ⟨4483, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩, ⟨5061, [(26, 1, 94461600)], [((26, 1, 109204983), 5)]⟩]
theorem r216 : E.rootsT (s10.El true) q216 = true := by decide +kernel
theorem g216 : ∀ c, c ∈ q216.map RI.c → FC.Gd E (26, 1, 94461600) 14 177 c := FC.gd_set facts geo8 num r216 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c10 true x T hl z10 hT
def q217 : List RI := [⟨5062, [(26, 1, 94461600)], [((26, 1, 109204983), 5)]⟩, ⟨5940, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩, ⟨6399, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩, ⟨6401, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩, ⟨6403, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩]
theorem r217 : E.rootsT (s10.El true) q217 = true := by decide +kernel
theorem g217 : ∀ c, c ∈ q217.map RI.c → FC.Gd E (26, 1, 94461600) 14 177 c := FC.gd_set facts geo8 num r217 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c10 true x T hl z10 hT
def q218 : List RI := [⟨44, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩]
theorem r218 : E.rootsT (s14.El false) q218 = true := by decide +kernel
theorem g218 : ∀ c, c ∈ q218.map RI.c → FC.Gd E (26, 1, 94461600) 14 177 c := fun c hc => by
  obtain rfl : c = 44 := by simpa [q218] using hc
  exact FC.gd_root (r := ⟨44, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r218 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s14.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c14 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z14 hJ
def q219 : List RI := [⟨6156, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩]
theorem r219 : E.rootsT (s14.El true) q219 = true := by decide +kernel
theorem g219 : ∀ c, c ∈ q219.map RI.c → FC.Gd E (26, 1, 94461600) 14 177 c := fun c hc => by
  obtain rfl : c = 6156 := by simpa [q219] using hc
  exact FC.gd_root (r := ⟨6156, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r219 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s14.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c14 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z14 hJ
def q220 : List RI := [⟨108, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩]
theorem r220 : E.rootsT (s19.El false) q220 = true := by decide +kernel
theorem g220 : ∀ c, c ∈ q220.map RI.c → FC.Gd E (26, 1, 94461600) 14 177 c := FC.gd_set facts geo8 num r220 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c19 false x T hl z19 hT
def q221 : List RI := [⟨117, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩, ⟨119, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩]
theorem r221 : E.rootsT (s18.El false) q221 = true := by decide +kernel
theorem g221 : ∀ c, c ∈ q221.map RI.c → FC.Gd E (26, 1, 94461600) 14 177 c := FC.gd_set facts geo8 num r221 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c18 false x T hl z18 hT
def q222 : List RI := [⟨351, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩, ⟨4725, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩]
theorem r222 : E.rootsT (s18.El true) q222 = true := by decide +kernel
theorem g222 : ∀ c, c ∈ q222.map RI.c → FC.Gd E (26, 1, 94461600) 14 177 c := FC.gd_set facts geo8 num r222 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c18 true x T hl z18 hT
def q223 : List RI := [⟨122, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩]
theorem r223 : E.rootsT (s1.El false) q223 = true := by decide +kernel
theorem g223 : ∀ c, c ∈ q223.map RI.c → FC.Gd E (26, 1, 94461600) 14 177 c := fun c hc => by
  obtain rfl : c = 122 := by simpa [q223] using hc
  exact FC.gd_root (r := ⟨122, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r223 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s1.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_split geo8 refl8 c1 (L' := s1k1) rfl rfl rfl d1_0 false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z1 hJ fun hJ => LocC.root_case geo8 refl8 c1k1 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z1k1 hJ
def q224 : List RI := [⟨5454, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩]
theorem r224 : E.rootsT (s1.El true) q224 = true := by decide +kernel
theorem g224 : ∀ c, c ∈ q224.map RI.c → FC.Gd E (26, 1, 94461600) 14 177 c := fun c hc => by
  obtain rfl : c = 5454 := by simpa [q224] using hc
  exact FC.gd_root (r := ⟨5454, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r224 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s1.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_split geo8 refl8 c1 (L' := s1k1) rfl rfl rfl d1_0 true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z1 hJ fun hJ => LocC.root_case geo8 refl8 c1k1 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z1k1 hJ
def q225 : List RI := [⟨125, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩]
theorem r225 : E.rootsT (s3.El false) q225 = true := by decide +kernel
theorem g225 : ∀ c, c ∈ q225.map RI.c → FC.Gd E (26, 1, 94461600) 14 177 c := fun c hc => by
  obtain rfl : c = 125 := by simpa [q225] using hc
  exact FC.gd_root (r := ⟨125, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r225 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s3.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_split geo8 refl8 c3 (L' := s3k1) rfl rfl rfl d3_0 false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z3 hJ fun hJ => LocC.root_case geo8 refl8 c3k1 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z3k1 hJ
def q226 : List RI := [⟨6183, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩]
theorem r226 : E.rootsT (s3.El true) q226 = true := by decide +kernel
theorem g226 : ∀ c, c ∈ q226.map RI.c → FC.Gd E (26, 1, 94461600) 14 177 c := fun c hc => by
  obtain rfl : c = 6183 := by simpa [q226] using hc
  exact FC.gd_root (r := ⟨6183, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r226 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s3.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_split geo8 refl8 c3 (L' := s3k1) rfl rfl rfl d3_0 true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z3 hJ fun hJ => LocC.root_case geo8 refl8 c3k1 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z3k1 hJ
def q227 : List RI := [⟨160, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩, ⟨400, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩, ⟨3562, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩]
theorem r227 : E.rootsT (s11.El false) q227 = true := by decide +kernel
theorem g227 : ∀ c, c ∈ q227.map RI.c → FC.Gd E (26, 1, 94461600) 14 177 c := FC.gd_set facts geo8 num r227 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c11 false x T hl z11 hT
/-- the page functions of the roots in this file -/
def R18 : List Nat := q216.map RI.c ++ (q217.map RI.c ++ (q218.map RI.c ++ (q219.map RI.c ++ (q220.map RI.c ++ (q221.map RI.c ++ (q222.map RI.c ++ (q223.map RI.c ++ (q224.map RI.c ++ (q225.map RI.c ++ (q226.map RI.c ++ (q227.map RI.c)))))))))))
theorem G18 : ∀ c, c ∈ R18 → FC.Gd E (26, 1, 94461600) 14 177 c := mem_app g216 (mem_app g217 (mem_app g218 (mem_app g219 (mem_app g220 (mem_app g221 (mem_app g222 (mem_app g223 (mem_app g224 (mem_app g225 (mem_app g226 (g227)))))))))))
end BookCrossing.K8.Len.N14
