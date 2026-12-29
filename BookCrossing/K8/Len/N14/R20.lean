import BookCrossing.K8.Len.N14.Cert
import BookCrossing.K8.Len.N14.S12
import BookCrossing.K8.Len.N14.S16
import BookCrossing.K8.Len.N14.S17
import BookCrossing.K8.Len.N14.S23
import BookCrossing.K8.Len.N14.S24
import BookCrossing.K8.Len.N14.S7
import BookCrossing.K8.Len.N14.S8
namespace BookCrossing.K8.Len.N14
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

def q240 : List RI := [⟨4329, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩]
theorem r240 : E.rootsT (s16.El true) q240 = true := by decide +kernel
theorem g240 : ∀ c, c ∈ q240.map RI.c → FC.Gd E (26, 1, 94461600) 14 177 c := FC.gd_set facts geo8 num r240 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c16 true x T hl z16 hT
def q241 : List RI := [⟨768, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩, ⟨5142, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩]
theorem r241 : E.rootsT (s17.El true) q241 = true := by decide +kernel
theorem g241 : ∀ c, c ∈ q241.map RI.c → FC.Gd E (26, 1, 94461600) 14 177 c := FC.gd_set facts geo8 num r241 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c17 true x T hl z17 hT
def q242 : List RI := [⟨1054, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩, ⟨1056, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩, ⟨1058, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩]
theorem r242 : E.rootsT (s17.El false) q242 = true := by decide +kernel
theorem g242 : ∀ c, c ∈ q242.map RI.c → FC.Gd E (26, 1, 94461600) 14 177 c := FC.gd_set facts geo8 num r242 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c17 false x T hl z17 hT
def q243 : List RI := [⟨770, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩]
theorem r243 : E.rootsT (s24.El false) q243 = true := by decide +kernel
theorem g243 : ∀ c, c ∈ q243.map RI.c → FC.Gd E (26, 1, 94461600) 14 177 c := fun c hc => by
  obtain rfl : c = 770 := by simpa [q243] using hc
  exact FC.gd_root (r := ⟨770, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r243 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s24.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c24 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z24 hJ
def q244 : List RI := [⟨5430, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩]
theorem r244 : E.rootsT (s24.El true) q244 = true := by decide +kernel
theorem g244 : ∀ c, c ∈ q244.map RI.c → FC.Gd E (26, 1, 94461600) 14 177 c := fun c hc => by
  obtain rfl : c = 5430 := by simpa [q244] using hc
  exact FC.gd_root (r := ⟨5430, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r244 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s24.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c24 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z24 hJ
def q245 : List RI := [⟨974, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩]
theorem r245 : E.rootsT (s7.El false) q245 = true := by decide +kernel
theorem g245 : ∀ c, c ∈ q245.map RI.c → FC.Gd E (26, 1, 94461600) 14 177 c := FC.gd_set facts geo8 num r245 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c7 false x T hl z7 hT
def q246 : List RI := [⟨4386, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩]
theorem r246 : E.rootsT (s7.El true) q246 = true := by decide +kernel
theorem g246 : ∀ c, c ∈ q246.map RI.c → FC.Gd E (26, 1, 94461600) 14 177 c := FC.gd_set facts geo8 num r246 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c7 true x T hl z7 hT
def q247 : List RI := [⟨1055, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩]
theorem r247 : E.rootsT (s12.El false) q247 = true := by decide +kernel
theorem g247 : ∀ c, c ∈ q247.map RI.c → FC.Gd E (26, 1, 94461600) 14 177 c := fun c hc => by
  obtain rfl : c = 1055 := by simpa [q247] using hc
  exact FC.gd_root (r := ⟨1055, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r247 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s12.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c12 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z12 hJ
def q248 : List RI := [⟨4413, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩]
theorem r248 : E.rootsT (s12.El true) q248 = true := by decide +kernel
theorem g248 : ∀ c, c ∈ q248.map RI.c → FC.Gd E (26, 1, 94461600) 14 177 c := fun c hc => by
  obtain rfl : c = 4413 := by simpa [q248] using hc
  exact FC.gd_root (r := ⟨4413, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r248 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s12.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c12 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z12 hJ
def q249 : List RI := [⟨1128, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩]
theorem r249 : E.rootsT (s23.El false) q249 = true := by decide +kernel
theorem g249 : ∀ c, c ∈ q249.map RI.c → FC.Gd E (26, 1, 94461600) 14 177 c := fun c hc => by
  obtain rfl : c = 1128 := by simpa [q249] using hc
  exact FC.gd_root (r := ⟨1128, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r249 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s23.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c23 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z23 hJ
def q250 : List RI := [⟨1416, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩]
theorem r250 : E.rootsT (s23.El true) q250 = true := by decide +kernel
theorem g250 : ∀ c, c ∈ q250.map RI.c → FC.Gd E (26, 1, 94461600) 14 177 c := fun c hc => by
  obtain rfl : c = 1416 := by simpa [q250] using hc
  exact FC.gd_root (r := ⟨1416, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r250 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s23.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c23 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z23 hJ
def q251 : List RI := [⟨1131, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩]
theorem r251 : E.rootsT (s8.El false) q251 = true := by decide +kernel
theorem g251 : ∀ c, c ∈ q251.map RI.c → FC.Gd E (26, 1, 94461600) 14 177 c := fun c hc => by
  obtain rfl : c = 1131 := by simpa [q251] using hc
  exact FC.gd_root (r := ⟨1131, [(26, 1, 94461600)], [((26, 1, 109204983), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r251 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s8.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c8 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z8 hJ
/-- the page functions of the roots in this file -/
def R20 : List Nat := q240.map RI.c ++ (q241.map RI.c ++ (q242.map RI.c ++ (q243.map RI.c ++ (q244.map RI.c ++ (q245.map RI.c ++ (q246.map RI.c ++ (q247.map RI.c ++ (q248.map RI.c ++ (q249.map RI.c ++ (q250.map RI.c ++ (q251.map RI.c)))))))))))
theorem G20 : ∀ c, c ∈ R20 → FC.Gd E (26, 1, 94461600) 14 177 c := mem_app g240 (mem_app g241 (mem_app g242 (mem_app g243 (mem_app g244 (mem_app g245 (mem_app g246 (mem_app g247 (mem_app g248 (mem_app g249 (mem_app g250 (g251)))))))))))
end BookCrossing.K8.Len.N14
