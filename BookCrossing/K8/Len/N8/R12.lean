import BookCrossing.K8.Len.N8.Cert
import BookCrossing.K8.Len.N8.S0
import BookCrossing.K8.Len.N8.S14
import BookCrossing.K8.Len.N8.S27
import BookCrossing.K8.Len.N8.S3
import BookCrossing.K8.Len.N8.S30
import BookCrossing.K8.Len.N8.S8
namespace BookCrossing.K8.Len.N8
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

def q144 : List RI := [⟨324, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨2511, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨4698, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩]
theorem r144 : E.rootsT (s27.El true) q144 = true := by decide +kernel
theorem g144 : ∀ c, c ∈ q144.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := FC.gd_set facts geo8 num r144 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c27 true x T hl z27 hT
def q145 : List RI := [⟨39, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩]
theorem r145 : E.rootsT (s8.El false) q145 = true := by decide +kernel
theorem g145 : ∀ c, c ∈ q145.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := fun c hc => by
  obtain rfl : c = 39 := by simpa [q145] using hc
  exact FC.gd_root (r := ⟨39, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r145 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s8.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c8 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z8 hJ
def q146 : List RI := [⟨1053, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩]
theorem r146 : E.rootsT (s8.El true) q146 = true := by decide +kernel
theorem g146 : ∀ c, c ∈ q146.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := fun c hc => by
  obtain rfl : c = 1053 := by simpa [q146] using hc
  exact FC.gd_root (r := ⟨1053, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r146 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s8.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c8 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z8 hJ
def q147 : List RI := [⟨40, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩]
theorem r147 : E.rootsT (s0.El false) q147 = true := by decide +kernel
theorem g147 : ∀ c, c ∈ q147.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := fun c hc => by
  obtain rfl : c = 40 := by simpa [q147] using hc
  exact FC.gd_root (r := ⟨40, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r147 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s0.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_split geo8 refl8 c0 (L' := s0k1) rfl rfl rfl d0_0 false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z0 hJ fun hJ => LocC.root_case geo8 refl8 c0k1 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z0k1 hJ
def q148 : List RI := [⟨41, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩]
theorem r148 : E.rootsT (s3.El false) q148 = true := by decide +kernel
theorem g148 : ∀ c, c ∈ q148.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := fun c hc => by
  obtain rfl : c = 41 := by simpa [q148] using hc
  exact FC.gd_root (r := ⟨41, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r148 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s3.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c3 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z3 hJ
def q149 : List RI := [⟨5427, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩]
theorem r149 : E.rootsT (s3.El true) q149 = true := by decide +kernel
theorem g149 : ∀ c, c ∈ q149.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := fun c hc => by
  obtain rfl : c = 5427 := by simpa [q149] using hc
  exact FC.gd_root (r := ⟨5427, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r149 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s3.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c3 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z3 hJ
def q150 : List RI := [⟨42, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨43, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨2229, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨2230, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨2958, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨2959, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩]
theorem r150 : E.rootsT (s30.El false) q150 = true := by decide +kernel
theorem g150 : ∀ c, c ∈ q150.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := FC.gd_set facts geo8 num r150 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c30 false x T hl z30 hT
def q151 : List RI := [⟨4416, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨4417, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩]
theorem r151 : E.rootsT (s30.El false) q151 = true := by decide +kernel
theorem g151 : ∀ c, c ∈ q151.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := FC.gd_set facts geo8 num r151 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c30 false x T hl z30 hT
def q152 : List RI := [⟨1782, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨1783, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨1784, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨1786, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨3969, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨3970, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩]
theorem r152 : E.rootsT (s30.El true) q152 = true := by decide +kernel
theorem g152 : ∀ c, c ∈ q152.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := FC.gd_set facts geo8 num r152 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c30 true x T hl z30 hT
def q153 : List RI := [⟨3971, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨3973, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩]
theorem r153 : E.rootsT (s30.El true) q153 = true := by decide +kernel
theorem g153 : ∀ c, c ∈ q153.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := FC.gd_set facts geo8 num r153 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c30 true x T hl z30 hT
def q154 : List RI := [⟨44, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩]
theorem r154 : E.rootsT (s14.El false) q154 = true := by decide +kernel
theorem g154 : ∀ c, c ∈ q154.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := fun c hc => by
  obtain rfl : c = 44 := by simpa [q154] using hc
  exact FC.gd_root (r := ⟨44, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r154 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s14.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c14 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z14 hJ
def q155 : List RI := [⟨6156, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩]
theorem r155 : E.rootsT (s14.El true) q155 = true := by decide +kernel
theorem g155 : ∀ c, c ∈ q155.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := fun c hc => by
  obtain rfl : c = 6156 := by simpa [q155] using hc
  exact FC.gd_root (r := ⟨6156, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r155 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s14.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c14 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z14 hJ
/-- the page functions of the roots in this file -/
def R12 : List Nat := q144.map RI.c ++ (q145.map RI.c ++ (q146.map RI.c ++ (q147.map RI.c ++ (q148.map RI.c ++ (q149.map RI.c ++ (q150.map RI.c ++ (q151.map RI.c ++ (q152.map RI.c ++ (q153.map RI.c ++ (q154.map RI.c ++ (q155.map RI.c)))))))))))
theorem G12 : ∀ c, c ∈ R12 → FC.Gd E (14, 1, 20637447) 8 45 c := mem_app g144 (mem_app g145 (mem_app g146 (mem_app g147 (mem_app g148 (mem_app g149 (mem_app g150 (mem_app g151 (mem_app g152 (mem_app g153 (mem_app g154 (g155)))))))))))
end BookCrossing.K8.Len.N8
