import BookCrossing.K8.Len.N15.Cert
import BookCrossing.K8.Len.N15.S1
import BookCrossing.K8.Len.N15.S12
import BookCrossing.K8.Len.N15.S15
import BookCrossing.K8.Len.N15.S16
import BookCrossing.K8.Len.N15.S19
import BookCrossing.K8.Len.N15.S30
namespace BookCrossing.K8.Len.N15
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

def q240 : List RI := [⟨365, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r240 : E.rootsT (s15.El false) q240 = true := by decide +kernel
theorem g240 : ∀ c, c ∈ q240.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := fun c hc => by
  obtain rfl : c = 365 := by simpa [q240] using hc
  exact FC.gd_root (r := ⟨365, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r240 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s15.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c15 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z15 hJ
def q241 : List RI := [⟨5463, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r241 : E.rootsT (s15.El true) q241 = true := by decide +kernel
theorem g241 : ∀ c, c ∈ q241.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := fun c hc => by
  obtain rfl : c = 5463 := by simpa [q241] using hc
  exact FC.gd_root (r := ⟨5463, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r241 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s15.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c15 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z15 hJ
def q242 : List RI := [⟨368, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r242 : E.rootsT (s1.El false) q242 = true := by decide +kernel
theorem g242 : ∀ c, c ∈ q242.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := fun c hc => by
  obtain rfl : c = 368 := by simpa [q242] using hc
  exact FC.gd_root (r := ⟨368, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r242 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s1.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    (cnQ_split false m1_0 2 12 x J hl (by decide)).elim
      (fun h1 => (cnQ_split false m1_1 4 10 x J hl (by decide)).elim
        (fun h2 => LocC.root_cnt geo8 refl8 c1 (Q := [(m1_0, true), (m1_1, true)]) rfl rfl k1 false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z1 hJ (cntP_cons h1 (cntP_cons h2 (cntP_nil))))
        (fun h2 => LocC.root_cnt geo8 refl8 c1k1 (Q := [(m1_0, true), (m1_1, false)]) rfl rfl k1k1 false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z1k1 (fun y hy => by rw [LocC.El_congr (L := s1) (L' := s1k1) rfl]; exact hJ y hy) (cntP_cons h1 (cntP_cons h2 (cntP_nil)))))
      (fun h1 => (cnQ_split false m1_2 2 12 x J hl (by decide)).elim
        (fun h2 => LocC.root_cnt geo8 refl8 c1k2 (Q := [(m1_0, false), (m1_2, true)]) rfl rfl k1k2 false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z1k2 (fun y hy => by rw [LocC.El_congr (L := s1) (L' := s1k2) rfl]; exact hJ y hy) (cntP_cons h1 (cntP_cons h2 (cntP_nil))))
        (fun h2 => LocC.root_cnt geo8 refl8 c1k3 (Q := [(m1_0, false), (m1_2, false)]) rfl rfl k1k3 false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z1k3 (fun y hy => by rw [LocC.El_congr (L := s1) (L' := s1k3) rfl]; exact hJ y hy) (cntP_cons h1 (cntP_cons h2 (cntP_nil)))))
def q243 : List RI := [⟨375, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨376, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨2589, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨2590, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨2833, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r243 : E.rootsT (s12.El false) q243 = true := by decide +kernel
theorem g243 : ∀ c, c ∈ q243.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := FC.gd_set facts geo8 num r243 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c12 false x T hl z12 hT
def q244 : List RI := [⟨4776, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨4777, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨5020, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r244 : E.rootsT (s12.El false) q244 = true := by decide +kernel
theorem g244 : ∀ c, c ∈ q244.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := FC.gd_set facts geo8 num r244 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c12 false x T hl z12 hT
def q245 : List RI := [⟨2061, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨2143, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨2144, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨4248, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨4330, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r245 : E.rootsT (s12.El true) q245 = true := by decide +kernel
theorem g245 : ∀ c, c ∈ q245.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := FC.gd_set facts geo8 num r245 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c12 true x T hl z12 hT
def q246 : List RI := [⟨4331, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨4339, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨4340, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r246 : E.rootsT (s12.El true) q246 = true := by decide +kernel
theorem g246 : ∀ c, c ∈ q246.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := FC.gd_set facts geo8 num r246 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c12 true x T hl z12 hT
def q247 : List RI := [⟨402, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r247 : E.rootsT (s19.El false) q247 = true := by decide +kernel
theorem g247 : ∀ c, c ∈ q247.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := fun c hc => by
  obtain rfl : c = 402 := by simpa [q247] using hc
  exact FC.gd_root (r := ⟨402, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r247 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s19.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c19 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z19 hJ
def q248 : List RI := [⟨2142, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r248 : E.rootsT (s19.El true) q248 = true := by decide +kernel
theorem g248 : ∀ c, c ∈ q248.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := fun c hc => by
  obtain rfl : c = 2142 := by simpa [q248] using hc
  exact FC.gd_root (r := ⟨2142, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r248 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s19.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c19 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z19 hJ
def q249 : List RI := [⟨403, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r249 : E.rootsT (s16.El false) q249 = true := by decide +kernel
theorem g249 : ∀ c, c ∈ q249.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := fun c hc => by
  obtain rfl : c = 403 := by simpa [q249] using hc
  exact FC.gd_root (r := ⟨403, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r249 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s16.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c16 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z16 hJ
def q250 : List RI := [⟨4329, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r250 : E.rootsT (s16.El true) q250 = true := by decide +kernel
theorem g250 : ∀ c, c ∈ q250.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := fun c hc => by
  obtain rfl : c = 4329 := by simpa [q250] using hc
  exact FC.gd_root (r := ⟨4329, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r250 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s16.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c16 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z16 hJ
def q251 : List RI := [⟨446, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨1904, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r251 : E.rootsT (s30.El false) q251 = true := by decide +kernel
theorem g251 : ∀ c, c ∈ q251.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := FC.gd_set facts geo8 num r251 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c30 false x T hl z30 hT
/-- the page functions of the roots in this file -/
def R20 : List Nat := q240.map RI.c ++ (q241.map RI.c ++ (q242.map RI.c ++ (q243.map RI.c ++ (q244.map RI.c ++ (q245.map RI.c ++ (q246.map RI.c ++ (q247.map RI.c ++ (q248.map RI.c ++ (q249.map RI.c ++ (q250.map RI.c ++ (q251.map RI.c)))))))))))
theorem G20 : ∀ c, c ∈ R20 → FC.Gd E (28, 1, 83880993) 15 208 c := mem_app g240 (mem_app g241 (mem_app g242 (mem_app g243 (mem_app g244 (mem_app g245 (mem_app g246 (mem_app g247 (mem_app g248 (mem_app g249 (mem_app g250 (g251)))))))))))
end BookCrossing.K8.Len.N15
