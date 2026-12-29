import BookCrossing.K8.Len.N8.Cert
import BookCrossing.K8.Len.N8.S15
import BookCrossing.K8.Len.N8.S16
import BookCrossing.K8.Len.N8.S29
import BookCrossing.K8.Len.N8.S32
import BookCrossing.K8.Len.N8.S38
namespace BookCrossing.K8.Len.N8
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

def q192 : List RI := [⟨225, [(14, 1, 20637447)], [((14, 1, 29314627), 5)]⟩, ⟨226, [(14, 1, 20637447)], [((14, 1, 29314627), 5)]⟩, ⟨227, [(14, 1, 20637447)], [((14, 1, 29314627), 5)]⟩, ⟨957, [(14, 1, 20637447)], [((14, 1, 29314627), 5)]⟩, ⟨959, [(14, 1, 20637447)], [((14, 1, 29314627), 5)]⟩, ⟨1332, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩]
theorem r192 : E.rootsT (s16.El true) q192 = true := by decide +kernel
theorem g192 : ∀ c, c ∈ q192.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := FC.gd_set facts geo8 num r192 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c16 true x T hl z16 hT
def q193 : List RI := [⟨2061, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨2062, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨2063, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨2414, [(14, 1, 20637447)], [((14, 1, 29314627), 5)]⟩, ⟨3144, [(14, 1, 20637447)], [((14, 1, 29314627), 5)]⟩, ⟨3146, [(14, 1, 20637447)], [((14, 1, 29314627), 5)]⟩]
theorem r193 : E.rootsT (s16.El true) q193 = true := by decide +kernel
theorem g193 : ∀ c, c ∈ q193.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := FC.gd_set facts geo8 num r193 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c16 true x T hl z16 hT
def q194 : List RI := [⟨3519, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨4248, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨4249, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨4250, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨4601, [(14, 1, 20637447)], [((14, 1, 29314627), 5)]⟩]
theorem r194 : E.rootsT (s16.El true) q194 = true := by decide +kernel
theorem g194 : ∀ c, c ∈ q194.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := FC.gd_set facts geo8 num r194 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c16 true x T hl z16 hT
def q195 : List RI := [⟨372, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨373, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨375, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨376, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨459, [(14, 1, 20637447)], [((14, 1, 29314627), 3)]⟩, ⟨1191, [(14, 1, 20637447)], [((14, 1, 29314627), 3)]⟩]
theorem r195 : E.rootsT (s16.El false) q195 = true := by decide +kernel
theorem g195 : ∀ c, c ∈ q195.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := FC.gd_set facts geo8 num r195 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c16 false x T hl z16 hT
def q196 : List RI := [⟨1192, [(14, 1, 20637447)], [((14, 1, 29314627), 3)]⟩, ⟨2562, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨2563, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨2646, [(14, 1, 20637447)], [((14, 1, 29314627), 3)]⟩, ⟨4749, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨4750, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩]
theorem r196 : E.rootsT (s16.El false) q196 = true := by decide +kernel
theorem g196 : ∀ c, c ∈ q196.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := FC.gd_set facts geo8 num r196 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c16 false x T hl z16 hT
def q197 : List RI := [⟨4833, [(14, 1, 20637447)], [((14, 1, 29314627), 3)]⟩, ⟨4834, [(14, 1, 20637447)], [((14, 1, 29314627), 3)]⟩, ⟨4835, [(14, 1, 20637447)], [((14, 1, 29314627), 3)]⟩, ⟨5565, [(14, 1, 20637447)], [((14, 1, 29314627), 3)]⟩, ⟨5566, [(14, 1, 20637447)], [((14, 1, 29314627), 3)]⟩]
theorem r197 : E.rootsT (s16.El false) q197 = true := by decide +kernel
theorem g197 : ∀ c, c ∈ q197.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := FC.gd_set facts geo8 num r197 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c16 false x T hl z16 hT
def q198 : List RI := [⟨134, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩]
theorem r198 : E.rootsT (s15.El false) q198 = true := by decide +kernel
theorem g198 : ∀ c, c ∈ q198.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := fun c hc => by
  obtain rfl : c = 134 := by simpa [q198] using hc
  exact FC.gd_root (r := ⟨134, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r198 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s15.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c15 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z15 hJ
def q199 : List RI := [⟨284, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩]
theorem r199 : E.rootsT (s38.El false) q199 = true := by decide +kernel
theorem g199 : ∀ c, c ∈ q199.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := fun c hc => by
  obtain rfl : c = 284 := by simpa [q199] using hc
  exact FC.gd_root (r := ⟨284, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r199 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s38.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c38 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z38 hJ
def q200 : List RI := [⟨5436, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩]
theorem r200 : E.rootsT (s38.El true) q200 = true := by decide +kernel
theorem g200 : ∀ c, c ∈ q200.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := fun c hc => by
  obtain rfl : c = 5436 := by simpa [q200] using hc
  exact FC.gd_root (r := ⟨5436, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r200 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s38.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c38 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z38 hJ
def q201 : List RI := [⟨325, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨2512, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨4699, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩]
theorem r201 : E.rootsT (s29.El false) q201 = true := by decide +kernel
theorem g201 : ∀ c, c ∈ q201.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := FC.gd_set facts geo8 num r201 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c29 false x T hl z29 hT
def q202 : List RI := [⟨2223, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨2224, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩, ⟨2225, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩]
theorem r202 : E.rootsT (s29.El true) q202 = true := by decide +kernel
theorem g202 : ∀ c, c ∈ q202.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := FC.gd_set facts geo8 num r202 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c29 true x T hl z29 hT
def q203 : List RI := [⟨326, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩]
theorem r203 : E.rootsT (s32.El false) q203 = true := by decide +kernel
theorem g203 : ∀ c, c ∈ q203.map RI.c → FC.Gd E (14, 1, 20637447) 8 45 c := fun c hc => by
  obtain rfl : c = 326 := by simpa [q203] using hc
  exact FC.gd_root (r := ⟨326, [(14, 1, 20637447)], [((14, 1, 29314627), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r203 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s32.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c32 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z32 hJ
/-- the page functions of the roots in this file -/
def R16 : List Nat := q192.map RI.c ++ (q193.map RI.c ++ (q194.map RI.c ++ (q195.map RI.c ++ (q196.map RI.c ++ (q197.map RI.c ++ (q198.map RI.c ++ (q199.map RI.c ++ (q200.map RI.c ++ (q201.map RI.c ++ (q202.map RI.c ++ (q203.map RI.c)))))))))))
theorem G16 : ∀ c, c ∈ R16 → FC.Gd E (14, 1, 20637447) 8 45 c := mem_app g192 (mem_app g193 (mem_app g194 (mem_app g195 (mem_app g196 (mem_app g197 (mem_app g198 (mem_app g199 (mem_app g200 (mem_app g201 (mem_app g202 (g203)))))))))))
end BookCrossing.K8.Len.N8
