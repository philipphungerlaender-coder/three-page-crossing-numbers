import BookCrossing.K8.Len.N15.Cert
import BookCrossing.K8.Len.N15.S27
import BookCrossing.K8.Len.N15.S37
import BookCrossing.K8.Len.N15.S7
namespace BookCrossing.K8.Len.N15
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

def q264 : List RI := [⟨1902, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r264 : E.rootsT (s37.El true) q264 = true := by decide +kernel
theorem g264 : ∀ c, c ∈ q264.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := fun c hc => by
  obtain rfl : c = 1902 := by simpa [q264] using hc
  exact FC.gd_root (r := ⟨1902, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r264 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s37.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c37 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z37 hJ
def q265 : List RI := [⟨1128, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r265 : E.rootsT (s27.El false) q265 = true := by decide +kernel
theorem g265 : ∀ c, c ∈ q265.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := fun c hc => by
  obtain rfl : c = 1128 := by simpa [q265] using hc
  exact FC.gd_root (r := ⟨1128, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r265 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s27.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c27 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z27 hJ
def q266 : List RI := [⟨1416, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r266 : E.rootsT (s27.El true) q266 = true := by decide +kernel
theorem g266 : ∀ c, c ∈ q266.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := fun c hc => by
  obtain rfl : c = 1416 := by simpa [q266] using hc
  exact FC.gd_root (r := ⟨1416, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r266 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s27.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c27 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z27 hJ
def q267 : List RI := [⟨1131, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r267 : E.rootsT (s7.El false) q267 = true := by decide +kernel
theorem g267 : ∀ c, c ∈ q267.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := fun c hc => by
  obtain rfl : c = 1131 := by simpa [q267] using hc
  exact FC.gd_root (r := ⟨1131, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r267 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s7.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    (cnQ_split false m7_0 2 12 x J hl (by decide)).elim
      (fun h1 => LocC.root_cnt geo8 refl8 c7 (Q := [(m7_0, true)]) rfl rfl k7 false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z7 hJ (cntP_cons h1 (cntP_nil)))
      (fun h1 => (cnQ_split false m7_1 2 12 x J hl (by decide)).elim
        (fun h2 => LocC.root_cnt geo8 refl8 c7k1 (Q := [(m7_0, false), (m7_1, true)]) rfl rfl k7k1 false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z7k1 (fun y hy => by rw [LocC.El_congr (L := s7) (L' := s7k1) rfl]; exact hJ y hy) (cntP_cons h1 (cntP_cons h2 (cntP_nil))))
        (fun h2 => LocC.root_cnt geo8 refl8 c7k2 (Q := [(m7_0, false), (m7_1, false)]) rfl rfl k7k2 false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z7k2 (fun y hy => by rw [LocC.El_congr (L := s7) (L' := s7k2) rfl]; exact hJ y hy) (cntP_cons h1 (cntP_cons h2 (cntP_nil)))))
/-- the page functions of the roots in this file -/
def R22 : List Nat := q264.map RI.c ++ (q265.map RI.c ++ (q266.map RI.c ++ (q267.map RI.c)))
theorem G22 : ∀ c, c ∈ R22 → FC.Gd E (28, 1, 83880993) 15 208 c := mem_app g264 (mem_app g265 (mem_app g266 (g267)))
end BookCrossing.K8.Len.N15
