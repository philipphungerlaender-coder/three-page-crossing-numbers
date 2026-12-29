import BookCrossing.K8.Len.N15.Cert
import BookCrossing.K8.Len.N15.S10
import BookCrossing.K8.Len.N15.S17
import BookCrossing.K8.Len.N15.S26
import BookCrossing.K8.Len.N15.S28
import BookCrossing.K8.Len.N15.S30
import BookCrossing.K8.Len.N15.S35
import BookCrossing.K8.Len.N15.S37
import BookCrossing.K8.Len.N15.S38
namespace BookCrossing.K8.Len.N15
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

def q252 : List RI := [⟨5490, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨5496, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r252 : E.rootsT (s30.El true) q252 = true := by decide +kernel
theorem g252 : ∀ c, c ∈ q252.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := FC.gd_set facts geo8 num r252 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c30 true x T hl z30 hT
def q253 : List RI := [⟨770, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r253 : E.rootsT (s26.El false) q253 = true := by decide +kernel
theorem g253 : ∀ c, c ∈ q253.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := fun c hc => by
  obtain rfl : c = 770 := by simpa [q253] using hc
  exact FC.gd_root (r := ⟨770, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r253 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s26.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c26 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z26 hJ
def q254 : List RI := [⟨5430, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r254 : E.rootsT (s26.El true) q254 = true := by decide +kernel
theorem g254 : ∀ c, c ∈ q254.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := fun c hc => by
  obtain rfl : c = 5430 := by simpa [q254] using hc
  exact FC.gd_root (r := ⟨5430, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r254 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s26.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c26 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z26 hJ
def q255 : List RI := [⟨812, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r255 : E.rootsT (s38.El false) q255 = true := by decide +kernel
theorem g255 : ∀ c, c ∈ q255.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := fun c hc => by
  obtain rfl : c = 812 := by simpa [q255] using hc
  exact FC.gd_root (r := ⟨812, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r255 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s38.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c38 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z38 hJ
def q256 : List RI := [⟨4404, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r256 : E.rootsT (s38.El true) q256 = true := by decide +kernel
theorem g256 : ∀ c, c ∈ q256.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := fun c hc => by
  obtain rfl : c = 4404 := by simpa [q256] using hc
  exact FC.gd_root (r := ⟨4404, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r256 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s38.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c38 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z38 hJ
def q257 : List RI := [⟨1013, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r257 : E.rootsT (s35.El false) q257 = true := by decide +kernel
theorem g257 : ∀ c, c ∈ q257.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := fun c hc => by
  obtain rfl : c = 1013 := by simpa [q257] using hc
  exact FC.gd_root (r := ⟨1013, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r257 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s35.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c35 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z35 hJ
def q258 : List RI := [⟨5439, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r258 : E.rootsT (s35.El true) q258 = true := by decide +kernel
theorem g258 : ∀ c, c ∈ q258.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := fun c hc => by
  obtain rfl : c = 5439 := by simpa [q258] using hc
  exact FC.gd_root (r := ⟨5439, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r258 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s35.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c35 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z35 hJ
def q259 : List RI := [⟨1054, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r259 : E.rootsT (s17.El false) q259 = true := by decide +kernel
theorem g259 : ∀ c, c ∈ q259.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := FC.gd_set facts geo8 num r259 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c17 false x T hl z17 hT
def q260 : List RI := [⟨1055, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r260 : E.rootsT (s10.El false) q260 = true := by decide +kernel
theorem g260 : ∀ c, c ∈ q260.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := fun c hc => by
  obtain rfl : c = 1055 := by simpa [q260] using hc
  exact FC.gd_root (r := ⟨1055, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r260 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s10.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    (cnQ_split false m10_0 7 7 x J hl (by decide)).elim
      (fun h1 => (cnQ_split false m10_1 3 11 x J hl (by decide)).elim
        (fun h2 => LocC.root_cnt geo8 refl8 c10 (Q := [(m10_0, true), (m10_1, true)]) rfl rfl k10 false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z10 hJ (cntP_cons h1 (cntP_cons h2 (cntP_nil))))
        (fun h2 => LocC.root_cnt geo8 refl8 c10k1 (Q := [(m10_0, true), (m10_1, false)]) rfl rfl k10k1 false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z10k1 (fun y hy => by rw [LocC.El_congr (L := s10) (L' := s10k1) rfl]; exact hJ y hy) (cntP_cons h1 (cntP_cons h2 (cntP_nil)))))
      (fun h1 => LocC.root_cnt geo8 refl8 c10k2 (Q := [(m10_0, false)]) rfl rfl k10k2 false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z10k2 (fun y hy => by rw [LocC.El_congr (L := s10) (L' := s10k2) rfl]; exact hJ y hy) (cntP_cons h1 (cntP_nil)))
def q261 : List RI := [⟨4413, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r261 : E.rootsT (s10.El true) q261 = true := by decide +kernel
theorem g261 : ∀ c, c ∈ q261.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := fun c hc => by
  obtain rfl : c = 4413 := by simpa [q261] using hc
  exact FC.gd_root (r := ⟨4413, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r261 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s10.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    (cnQ_split true m10_0 7 7 x J hl (by decide)).elim
      (fun h1 => (cnQ_split true m10_1 3 11 x J hl (by decide)).elim
        (fun h2 => LocC.root_cnt geo8 refl8 c10 (Q := [(m10_0, true), (m10_1, true)]) rfl rfl k10 true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z10 hJ (cntP_cons h1 (cntP_cons h2 (cntP_nil))))
        (fun h2 => LocC.root_cnt geo8 refl8 c10k1 (Q := [(m10_0, true), (m10_1, false)]) rfl rfl k10k1 true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z10k1 (fun y hy => by rw [LocC.El_congr (L := s10) (L' := s10k1) rfl]; exact hJ y hy) (cntP_cons h1 (cntP_cons h2 (cntP_nil)))))
      (fun h1 => LocC.root_cnt geo8 refl8 c10k2 (Q := [(m10_0, false)]) rfl rfl k10k2 true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z10k2 (fun y hy => by rw [LocC.El_congr (L := s10) (L' := s10k2) rfl]; exact hJ y hy) (cntP_cons h1 (cntP_nil)))
def q262 : List RI := [⟨1094, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r262 : E.rootsT (s28.El false) q262 = true := by decide +kernel
theorem g262 : ∀ c, c ∈ q262.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := FC.gd_set facts geo8 num r262 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c28 false x T hl z28 hT
def q263 : List RI := [⟨1122, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r263 : E.rootsT (s37.El false) q263 = true := by decide +kernel
theorem g263 : ∀ c, c ∈ q263.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := fun c hc => by
  obtain rfl : c = 1122 := by simpa [q263] using hc
  exact FC.gd_root (r := ⟨1122, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r263 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s37.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c37 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z37 hJ
/-- the page functions of the roots in this file -/
def R21 : List Nat := q252.map RI.c ++ (q253.map RI.c ++ (q254.map RI.c ++ (q255.map RI.c ++ (q256.map RI.c ++ (q257.map RI.c ++ (q258.map RI.c ++ (q259.map RI.c ++ (q260.map RI.c ++ (q261.map RI.c ++ (q262.map RI.c ++ (q263.map RI.c)))))))))))
theorem G21 : ∀ c, c ∈ R21 → FC.Gd E (28, 1, 83880993) 15 208 c := mem_app g252 (mem_app g253 (mem_app g254 (mem_app g255 (mem_app g256 (mem_app g257 (mem_app g258 (mem_app g259 (mem_app g260 (mem_app g261 (mem_app g262 (g263)))))))))))
end BookCrossing.K8.Len.N15
