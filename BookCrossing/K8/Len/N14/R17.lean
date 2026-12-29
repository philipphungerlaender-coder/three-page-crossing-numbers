import BookCrossing.K8.Len.N14.Cert
import BookCrossing.K8.Len.N14.S10
import BookCrossing.K8.Len.N14.S2
import BookCrossing.K8.Len.N14.S4
namespace BookCrossing.K8.Len.N14
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

def q204 : List RI := [⟨40, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩]
theorem r204 : E.rootsT (s2.El false) q204 = true := by decide +kernel
theorem g204 : ∀ c, c ∈ q204.map RI.c → FC.Gd E (26, 1, 94461600) 14 177 c := fun c hc => by
  obtain rfl : c = 40 := by simpa [q204] using hc
  exact FC.gd_root (r := ⟨40, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r204 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s2.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_split geo8 refl8 c2 (L' := s2k1) rfl rfl rfl d2_0 false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z2 hJ fun hJ => LocC.root_case geo8 refl8 c2k1 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z2k1 hJ
def q205 : List RI := [⟨41, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩]
theorem r205 : E.rootsT (s4.El false) q205 = true := by decide +kernel
theorem g205 : ∀ c, c ∈ q205.map RI.c → FC.Gd E (26, 1, 94461600) 14 177 c := fun c hc => by
  obtain rfl : c = 41 := by simpa [q205] using hc
  exact FC.gd_root (r := ⟨41, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r205 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s4.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_split geo8 refl8 c4 (L' := s4k1) rfl rfl rfl d4_0 false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z4 hJ fun hJ => LocC.root_case geo8 refl8 c4k1 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z4k1 hJ
def q206 : List RI := [⟨5427, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩]
theorem r206 : E.rootsT (s4.El true) q206 = true := by decide +kernel
theorem g206 : ∀ c, c ∈ q206.map RI.c → FC.Gd E (26, 1, 94461600) 14 177 c := fun c hc => by
  obtain rfl : c = 5427 := by simpa [q206] using hc
  exact FC.gd_root (r := ⟨5427, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r206 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s4.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_split geo8 refl8 c4 (L' := s4k1) rfl rfl rfl d4_0 true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z4 hJ fun hJ => LocC.root_case geo8 refl8 c4k1 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z4k1 hJ
def q207 : List RI := [⟨51, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩, ⟨52, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩, ⟨53, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩, ⟨109, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩, ⟨110, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩]
theorem r207 : E.rootsT (s10.El false) q207 = true := by decide +kernel
theorem g207 : ∀ c, c ∈ q207.map RI.c → FC.Gd E (26, 1, 94461600) 14 177 c := FC.gd_set facts geo8 num r207 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c10 false x T hl z10 hT
def q208 : List RI := [⟨116, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩, ⟨132, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩, ⟨133, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩, ⟨134, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩, ⟨396, [(26, 1, 94461600)], [((26, 1, 109204983), 7)]⟩]
theorem r208 : E.rootsT (s10.El false) q208 = true := by decide +kernel
theorem g208 : ∀ c, c ∈ q208.map RI.c → FC.Gd E (26, 1, 94461600) 14 177 c := FC.gd_set facts geo8 num r208 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c10 false x T hl z10 hT
def q209 : List RI := [⟨1125, [(26, 1, 94461600)], [((26, 1, 109204983), 3)]⟩, ⟨1126, [(26, 1, 94461600)], [((26, 1, 109204983), 3)]⟩, ⟨1127, [(26, 1, 94461600)], [((26, 1, 109204983), 3)]⟩, ⟨2238, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩, ⟨2239, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩]
theorem r209 : E.rootsT (s10.El false) q209 = true := by decide +kernel
theorem g209 : ∀ c, c ∈ q209.map RI.c → FC.Gd E (26, 1, 94461600) 14 177 c := FC.gd_set facts geo8 num r209 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c10 false x T hl z10 hT
def q210 : List RI := [⟨2296, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩, ⟨2297, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩, ⟨2583, [(26, 1, 94461600)], [((26, 1, 109204983), 7)]⟩, ⟨2590, [(26, 1, 94461600)], [((26, 1, 109204983), 7)]⟩, ⟨2969, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩]
theorem r210 : E.rootsT (s10.El false) q210 = true := by decide +kernel
theorem g210 : ∀ c, c ∈ q210.map RI.c → FC.Gd E (26, 1, 94461600) 14 177 c := FC.gd_set facts geo8 num r210 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c10 false x T hl z10 hT
def q211 : List RI := [⟨3313, [(26, 1, 94461600)], [((26, 1, 109204983), 3)]⟩, ⟨3314, [(26, 1, 94461600)], [((26, 1, 109204983), 3)]⟩, ⟨4402, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩, ⟨4425, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩, ⟨4426, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩]
theorem r211 : E.rootsT (s10.El false) q211 = true := by decide +kernel
theorem g211 : ∀ c, c ∈ q211.map RI.c → FC.Gd E (26, 1, 94461600) 14 177 c := FC.gd_set facts geo8 num r211 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c10 false x T hl z10 hT
def q212 : List RI := [⟨4427, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩, ⟨4484, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩, ⟨4770, [(26, 1, 94461600)], [((26, 1, 109204983), 7)]⟩, ⟨4777, [(26, 1, 94461600)], [((26, 1, 109204983), 7)]⟩]
theorem r212 : E.rootsT (s10.El false) q212 = true := by decide +kernel
theorem g212 : ∀ c, c ∈ q212.map RI.c → FC.Gd E (26, 1, 94461600) 14 177 c := FC.gd_set facts geo8 num r212 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c10 false x T hl z10 hT
def q213 : List RI := [⟨685, [(26, 1, 94461600)], [((26, 1, 109204983), 1)]⟩, ⟨686, [(26, 1, 94461600)], [((26, 1, 109204983), 1)]⟩, ⟨687, [(26, 1, 94461600)], [((26, 1, 109204983), 5)]⟩, ⟨2025, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩, ⟨2026, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩]
theorem r213 : E.rootsT (s10.El true) q213 = true := by decide +kernel
theorem g213 : ∀ c, c ∈ q213.map RI.c → FC.Gd E (26, 1, 94461600) 14 177 c := FC.gd_set facts geo8 num r213 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c10 true x T hl z10 hT
def q214 : List RI := [⟨2027, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩, ⟨2052, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩, ⟨2270, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩, ⟨2295, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩, ⟨2874, [(26, 1, 94461600)], [((26, 1, 109204983), 5)]⟩]
theorem r214 : E.rootsT (s10.El true) q214 = true := by decide +kernel
theorem g214 : ∀ c, c ∈ q214.map RI.c → FC.Gd E (26, 1, 94461600) 14 177 c := FC.gd_set facts geo8 num r214 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c10 true x T hl z10 hT
def q215 : List RI := [⟨2875, [(26, 1, 94461600)], [((26, 1, 109204983), 5)]⟩, ⟨4212, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩, ⟨4213, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩, ⟨4214, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩, ⟨4239, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩]
theorem r215 : E.rootsT (s10.El true) q215 = true := by decide +kernel
theorem g215 : ∀ c, c ∈ q215.map RI.c → FC.Gd E (26, 1, 94461600) 14 177 c := FC.gd_set facts geo8 num r215 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c10 true x T hl z10 hT
/-- the page functions of the roots in this file -/
def R17 : List Nat := q204.map RI.c ++ (q205.map RI.c ++ (q206.map RI.c ++ (q207.map RI.c ++ (q208.map RI.c ++ (q209.map RI.c ++ (q210.map RI.c ++ (q211.map RI.c ++ (q212.map RI.c ++ (q213.map RI.c ++ (q214.map RI.c ++ (q215.map RI.c)))))))))))
theorem G17 : ∀ c, c ∈ R17 → FC.Gd E (26, 1, 94461600) 14 177 c := mem_app g204 (mem_app g205 (mem_app g206 (mem_app g207 (mem_app g208 (mem_app g209 (mem_app g210 (mem_app g211 (mem_app g212 (mem_app g213 (mem_app g214 (g215)))))))))))
end BookCrossing.K8.Len.N14
