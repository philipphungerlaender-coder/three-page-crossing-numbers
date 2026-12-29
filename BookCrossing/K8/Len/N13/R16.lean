import BookCrossing.K8.Len.N13.Cert
import BookCrossing.K8.Len.N13.S1
import BookCrossing.K8.Len.N13.S20
import BookCrossing.K8.Len.N13.S27
import BookCrossing.K8.Len.N13.S30
import BookCrossing.K8.Len.N13.S4
import BookCrossing.K8.Len.N13.S40
import BookCrossing.K8.Len.N13.S41
namespace BookCrossing.K8.Len.N13
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

def q192 : List RI := [⟨351, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩, ⟨4725, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r192 : E.rootsT (s20.El true) q192 = true := by decide +kernel
theorem g192 : ∀ c, c ∈ q192.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := FC.gd_set facts geo8 num r192 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c20 true x T hl z20 hT
def q193 : List RI := [⟨122, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r193 : E.rootsT (s1.El false) q193 = true := by decide +kernel
theorem g193 : ∀ c, c ∈ q193.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := fun c hc => by
  obtain rfl : c = 122 := by simpa [q193] using hc
  exact FC.gd_root (r := ⟨122, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r193 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s1.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_split geo8 refl8 c1 (L' := s1k1) rfl rfl rfl d1_0 false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z1 hJ fun hJ => LocC.root_case geo8 refl8 c1k1 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z1k1 hJ
def q194 : List RI := [⟨5454, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r194 : E.rootsT (s1.El true) q194 = true := by decide +kernel
theorem g194 : ∀ c, c ∈ q194.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := fun c hc => by
  obtain rfl : c = 5454 := by simpa [q194] using hc
  exact FC.gd_root (r := ⟨5454, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r194 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s1.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_split geo8 refl8 c1 (L' := s1k1) rfl rfl rfl d1_0 true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z1 hJ fun hJ => LocC.root_case geo8 refl8 c1k1 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z1k1 hJ
def q195 : List RI := [⟨125, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r195 : E.rootsT (s4.El false) q195 = true := by decide +kernel
theorem g195 : ∀ c, c ∈ q195.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := fun c hc => by
  obtain rfl : c = 125 := by simpa [q195] using hc
  exact FC.gd_root (r := ⟨125, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r195 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s4.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_split geo8 refl8 c4 (L' := s4k1) rfl rfl rfl d4_0 false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z4 hJ fun hJ => LocC.root_case geo8 refl8 c4k1 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z4k1 hJ
def q196 : List RI := [⟨6183, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r196 : E.rootsT (s4.El true) q196 = true := by decide +kernel
theorem g196 : ∀ c, c ∈ q196.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := fun c hc => by
  obtain rfl : c = 6183 := by simpa [q196] using hc
  exact FC.gd_root (r := ⟨6183, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r196 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s4.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_split geo8 refl8 c4 (L' := s4k1) rfl rfl rfl d4_0 true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z4 hJ fun hJ => LocC.root_case geo8 refl8 c4k1 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z4k1 hJ
def q197 : List RI := [⟨282, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r197 : E.rootsT (s40.El false) q197 = true := by decide +kernel
theorem g197 : ∀ c, c ∈ q197.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := FC.gd_set facts geo8 num r197 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c40 false x T hl z40 hT
def q198 : List RI := [⟨1062, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r198 : E.rootsT (s40.El true) q198 = true := by decide +kernel
theorem g198 : ∀ c, c ∈ q198.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := FC.gd_set facts geo8 num r198 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c40 true x T hl z40 hT
def q199 : List RI := [⟨284, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r199 : E.rootsT (s41.El false) q199 = true := by decide +kernel
theorem g199 : ∀ c, c ∈ q199.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := fun c hc => by
  obtain rfl : c = 284 := by simpa [q199] using hc
  exact FC.gd_root (r := ⟨284, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r199 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s41.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c41 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z41 hJ
def q200 : List RI := [⟨5436, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r200 : E.rootsT (s41.El true) q200 = true := by decide +kernel
theorem g200 : ∀ c, c ∈ q200.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := fun c hc => by
  obtain rfl : c = 5436 := by simpa [q200] using hc
  exact FC.gd_root (r := ⟨5436, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r200 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s41.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c41 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z41 hJ
def q201 : List RI := [⟨325, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r201 : E.rootsT (s27.El false) q201 = true := by decide +kernel
theorem g201 : ∀ c, c ∈ q201.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := FC.gd_set facts geo8 num r201 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c27 false x T hl z27 hT
def q202 : List RI := [⟨2223, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r202 : E.rootsT (s27.El true) q202 = true := by decide +kernel
theorem g202 : ∀ c, c ∈ q202.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := FC.gd_set facts geo8 num r202 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c27 true x T hl z27 hT
def q203 : List RI := [⟨326, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩]
theorem r203 : E.rootsT (s30.El false) q203 = true := by decide +kernel
theorem g203 : ∀ c, c ∈ q203.map RI.c → FC.Gd E (24, 1, 22871629) 13 149 c := fun c hc => by
  obtain rfl : c = 326 := by simpa [q203] using hc
  exact FC.gd_root (r := ⟨326, [(24, 1, 22871629)], [((24, 1, 26819453), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r203 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s30.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c30 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z30 hJ
/-- the page functions of the roots in this file -/
def R16 : List Nat := q192.map RI.c ++ (q193.map RI.c ++ (q194.map RI.c ++ (q195.map RI.c ++ (q196.map RI.c ++ (q197.map RI.c ++ (q198.map RI.c ++ (q199.map RI.c ++ (q200.map RI.c ++ (q201.map RI.c ++ (q202.map RI.c ++ (q203.map RI.c)))))))))))
theorem G16 : ∀ c, c ∈ R16 → FC.Gd E (24, 1, 22871629) 13 149 c := mem_app g192 (mem_app g193 (mem_app g194 (mem_app g195 (mem_app g196 (mem_app g197 (mem_app g198 (mem_app g199 (mem_app g200 (mem_app g201 (mem_app g202 (g203)))))))))))
end BookCrossing.K8.Len.N13
