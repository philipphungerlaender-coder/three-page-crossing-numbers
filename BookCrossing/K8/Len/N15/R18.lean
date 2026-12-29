import BookCrossing.K8.Len.N15.Cert
import BookCrossing.K8.Len.N15.S0
import BookCrossing.K8.Len.N15.S13
import BookCrossing.K8.Len.N15.S18
import BookCrossing.K8.Len.N15.S33
import BookCrossing.K8.Len.N15.S34
import BookCrossing.K8.Len.N15.S36
import BookCrossing.K8.Len.N15.S4
namespace BookCrossing.K8.Len.N15
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

def q216 : List RI := [⟨2101, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨2104, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨2346, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨2347, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨2348, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r216 : E.rootsT (s13.El false) q216 = true := by decide +kernel
theorem g216 : ∀ c, c ∈ q216.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := FC.gd_set facts geo8 num r216 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c13 false x T hl z13 hT
def q217 : List RI := [⟨4291, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨4534, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨4535, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨6478, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r217 : E.rootsT (s13.El false) q217 = true := by decide +kernel
theorem g217 : ∀ c, c ∈ q217.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := FC.gd_set facts geo8 num r217 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c13 false x T hl z13 hT
def q218 : List RI := [⟨83, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r218 : E.rootsT (s36.El false) q218 = true := by decide +kernel
theorem g218 : ∀ c, c ∈ q218.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := fun c hc => by
  obtain rfl : c = 83 := by simpa [q218] using hc
  exact FC.gd_root (r := ⟨83, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r218 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s36.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c36 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z36 hJ
def q219 : List RI := [⟨4401, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r219 : E.rootsT (s36.El true) q219 = true := by decide +kernel
theorem g219 : ∀ c, c ∈ q219.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := fun c hc => by
  obtain rfl : c = 4401 := by simpa [q219] using hc
  exact FC.gd_root (r := ⟨4401, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r219 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s36.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c36 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z36 hJ
def q220 : List RI := [⟨85, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r220 : E.rootsT (s34.El false) q220 = true := by decide +kernel
theorem g220 : ∀ c, c ∈ q220.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := FC.gd_set facts geo8 num r220 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c34 false x T hl z34 hT
def q221 : List RI := [⟨2943, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r221 : E.rootsT (s34.El true) q221 = true := by decide +kernel
theorem g221 : ∀ c, c ∈ q221.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := FC.gd_set facts geo8 num r221 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c34 true x T hl z34 hT
def q222 : List RI := [⟨108, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r222 : E.rootsT (s18.El false) q222 = true := by decide +kernel
theorem g222 : ∀ c, c ∈ q222.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := FC.gd_set facts geo8 num r222 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c18 false x T hl z18 hT
def q223 : List RI := [⟨122, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r223 : E.rootsT (s0.El false) q223 = true := by decide +kernel
theorem g223 : ∀ c, c ∈ q223.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := fun c hc => by
  obtain rfl : c = 122 := by simpa [q223] using hc
  exact FC.gd_root (r := ⟨122, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r223 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s0.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    (cnQ_split false m0_0 3 11 x J hl (by decide)).elim
      (fun h1 => (cnQ_split false m0_1 6 8 x J hl (by decide)).elim
        (fun h2 => (cnQ_split false m0_2 2 12 x J hl (by decide)).elim
          (fun h3 => LocC.root_cnt geo8 refl8 c0 (Q := [(m0_0, true), (m0_1, true), (m0_2, true)]) rfl rfl k0 false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z0 hJ (cntP_cons h1 (cntP_cons h2 (cntP_cons h3 (cntP_nil)))))
          (fun h3 => LocC.root_cnt geo8 refl8 c0k1 (Q := [(m0_0, true), (m0_1, true), (m0_2, false)]) rfl rfl k0k1 false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z0k1 (fun y hy => by rw [LocC.El_congr (L := s0) (L' := s0k1) rfl]; exact hJ y hy) (cntP_cons h1 (cntP_cons h2 (cntP_cons h3 (cntP_nil))))))
        (fun h2 => LocC.root_cnt geo8 refl8 c0k2 (Q := [(m0_0, true), (m0_1, false)]) rfl rfl k0k2 false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z0k2 (fun y hy => by rw [LocC.El_congr (L := s0) (L' := s0k2) rfl]; exact hJ y hy) (cntP_cons h1 (cntP_cons h2 (cntP_nil)))))
      (fun h1 => (cnQ_split false m0_3 4 10 x J hl (by decide)).elim
        (fun h2 => LocC.root_cnt geo8 refl8 c0k3 (Q := [(m0_0, false), (m0_3, true)]) rfl rfl k0k3 false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z0k3 (fun y hy => by rw [LocC.El_congr (L := s0) (L' := s0k3) rfl]; exact hJ y hy) (cntP_cons h1 (cntP_cons h2 (cntP_nil))))
        (fun h2 => (cnQ_split false m0_4 3 11 x J hl (by decide)).elim
          (fun h3 => LocC.root_cnt geo8 refl8 c0k4 (Q := [(m0_0, false), (m0_3, false), (m0_4, true)]) rfl rfl k0k4 false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z0k4 (fun y hy => by rw [LocC.El_congr (L := s0) (L' := s0k4) rfl]; exact hJ y hy) (cntP_cons h1 (cntP_cons h2 (cntP_cons h3 (cntP_nil)))))
          (fun h3 => LocC.root_cnt geo8 refl8 c0k5 (Q := [(m0_0, false), (m0_3, false), (m0_4, false)]) rfl rfl k0k5 false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z0k5 (fun y hy => by rw [LocC.El_congr (L := s0) (L' := s0k5) rfl]; exact hJ y hy) (cntP_cons h1 (cntP_cons h2 (cntP_cons h3 (cntP_nil)))))))
def q224 : List RI := [⟨5454, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r224 : E.rootsT (s0.El true) q224 = true := by decide +kernel
theorem g224 : ∀ c, c ∈ q224.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := fun c hc => by
  obtain rfl : c = 5454 := by simpa [q224] using hc
  exact FC.gd_root (r := ⟨5454, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r224 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s0.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    (cnQ_split true m0_0 3 11 x J hl (by decide)).elim
      (fun h1 => (cnQ_split true m0_1 6 8 x J hl (by decide)).elim
        (fun h2 => (cnQ_split true m0_2 2 12 x J hl (by decide)).elim
          (fun h3 => LocC.root_cnt geo8 refl8 c0 (Q := [(m0_0, true), (m0_1, true), (m0_2, true)]) rfl rfl k0 true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z0 hJ (cntP_cons h1 (cntP_cons h2 (cntP_cons h3 (cntP_nil)))))
          (fun h3 => LocC.root_cnt geo8 refl8 c0k1 (Q := [(m0_0, true), (m0_1, true), (m0_2, false)]) rfl rfl k0k1 true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z0k1 (fun y hy => by rw [LocC.El_congr (L := s0) (L' := s0k1) rfl]; exact hJ y hy) (cntP_cons h1 (cntP_cons h2 (cntP_cons h3 (cntP_nil))))))
        (fun h2 => LocC.root_cnt geo8 refl8 c0k2 (Q := [(m0_0, true), (m0_1, false)]) rfl rfl k0k2 true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z0k2 (fun y hy => by rw [LocC.El_congr (L := s0) (L' := s0k2) rfl]; exact hJ y hy) (cntP_cons h1 (cntP_cons h2 (cntP_nil)))))
      (fun h1 => (cnQ_split true m0_3 4 10 x J hl (by decide)).elim
        (fun h2 => LocC.root_cnt geo8 refl8 c0k3 (Q := [(m0_0, false), (m0_3, true)]) rfl rfl k0k3 true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z0k3 (fun y hy => by rw [LocC.El_congr (L := s0) (L' := s0k3) rfl]; exact hJ y hy) (cntP_cons h1 (cntP_cons h2 (cntP_nil))))
        (fun h2 => (cnQ_split true m0_4 3 11 x J hl (by decide)).elim
          (fun h3 => LocC.root_cnt geo8 refl8 c0k4 (Q := [(m0_0, false), (m0_3, false), (m0_4, true)]) rfl rfl k0k4 true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z0k4 (fun y hy => by rw [LocC.El_congr (L := s0) (L' := s0k4) rfl]; exact hJ y hy) (cntP_cons h1 (cntP_cons h2 (cntP_cons h3 (cntP_nil)))))
          (fun h3 => LocC.root_cnt geo8 refl8 c0k5 (Q := [(m0_0, false), (m0_3, false), (m0_4, false)]) rfl rfl k0k5 true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z0k5 (fun y hy => by rw [LocC.El_congr (L := s0) (L' := s0k5) rfl]; exact hJ y hy) (cntP_cons h1 (cntP_cons h2 (cntP_cons h3 (cntP_nil)))))))
def q225 : List RI := [⟨125, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r225 : E.rootsT (s4.El false) q225 = true := by decide +kernel
theorem g225 : ∀ c, c ∈ q225.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := fun c hc => by
  obtain rfl : c = 125 := by simpa [q225] using hc
  exact FC.gd_root (r := ⟨125, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r225 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s4.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    (cnQ_split false m4_0 5 9 x J hl (by decide)).elim
      (fun h1 => (cnQ_split false m4_1 8 6 x J hl (by decide)).elim
        (fun h2 => LocC.root_cnt geo8 refl8 c4 (Q := [(m4_0, true), (m4_1, true)]) rfl rfl k4 false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z4 hJ (cntP_cons h1 (cntP_cons h2 (cntP_nil))))
        (fun h2 => LocC.root_cnt geo8 refl8 c4k1 (Q := [(m4_0, true), (m4_1, false)]) rfl rfl k4k1 false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z4k1 (fun y hy => by rw [LocC.El_congr (L := s4) (L' := s4k1) rfl]; exact hJ y hy) (cntP_cons h1 (cntP_cons h2 (cntP_nil)))))
      (fun h1 => (cnQ_split false m4_2 4 10 x J hl (by decide)).elim
        (fun h2 => (cnQ_split false m4_3 5 9 x J hl (by decide)).elim
          (fun h3 => LocC.root_cnt geo8 refl8 c4k2 (Q := [(m4_0, false), (m4_2, true), (m4_3, true)]) rfl rfl k4k2 false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z4k2 (fun y hy => by rw [LocC.El_congr (L := s4) (L' := s4k2) rfl]; exact hJ y hy) (cntP_cons h1 (cntP_cons h2 (cntP_cons h3 (cntP_nil)))))
          (fun h3 => LocC.root_cnt geo8 refl8 c4k3 (Q := [(m4_0, false), (m4_2, true), (m4_3, false)]) rfl rfl k4k3 false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z4k3 (fun y hy => by rw [LocC.El_congr (L := s4) (L' := s4k3) rfl]; exact hJ y hy) (cntP_cons h1 (cntP_cons h2 (cntP_cons h3 (cntP_nil))))))
        (fun h2 => (cnQ_split false m4_4 1 13 x J hl (by decide)).elim
          (fun h3 => (cnQ_split false m4_5 2 12 x J hl (by decide)).elim
            (fun h4 => LocC.root_cnt geo8 refl8 c4k4 (Q := [(m4_0, false), (m4_2, false), (m4_4, true), (m4_5, true)]) rfl rfl k4k4 false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z4k4 (fun y hy => by rw [LocC.El_congr (L := s4) (L' := s4k4) rfl]; exact hJ y hy) (cntP_cons h1 (cntP_cons h2 (cntP_cons h3 (cntP_cons h4 (cntP_nil))))))
            (fun h4 => LocC.root_cnt geo8 refl8 c4k5 (Q := [(m4_0, false), (m4_2, false), (m4_4, true), (m4_5, false)]) rfl rfl k4k5 false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z4k5 (fun y hy => by rw [LocC.El_congr (L := s4) (L' := s4k5) rfl]; exact hJ y hy) (cntP_cons h1 (cntP_cons h2 (cntP_cons h3 (cntP_cons h4 (cntP_nil)))))))
          (fun h3 => (cnQ_split false m4_6 4 10 x J hl (by decide)).elim
            (fun h4 => LocC.root_cnt geo8 refl8 c4k6 (Q := [(m4_0, false), (m4_2, false), (m4_4, false), (m4_6, true)]) rfl rfl k4k6 false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z4k6 (fun y hy => by rw [LocC.El_congr (L := s4) (L' := s4k6) rfl]; exact hJ y hy) (cntP_cons h1 (cntP_cons h2 (cntP_cons h3 (cntP_cons h4 (cntP_nil))))))
            (fun h4 => LocC.root_cnt geo8 refl8 c4k7 (Q := [(m4_0, false), (m4_2, false), (m4_4, false), (m4_6, false)]) rfl rfl k4k7 false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z4k7 (fun y hy => by rw [LocC.El_congr (L := s4) (L' := s4k7) rfl]; exact hJ y hy) (cntP_cons h1 (cntP_cons h2 (cntP_cons h3 (cntP_cons h4 (cntP_nil)))))))))
def q226 : List RI := [⟨6183, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r226 : E.rootsT (s4.El true) q226 = true := by decide +kernel
theorem g226 : ∀ c, c ∈ q226.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := fun c hc => by
  obtain rfl : c = 6183 := by simpa [q226] using hc
  exact FC.gd_root (r := ⟨6183, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r226 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s4.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    (cnQ_split true m4_0 5 9 x J hl (by decide)).elim
      (fun h1 => (cnQ_split true m4_1 8 6 x J hl (by decide)).elim
        (fun h2 => LocC.root_cnt geo8 refl8 c4 (Q := [(m4_0, true), (m4_1, true)]) rfl rfl k4 true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z4 hJ (cntP_cons h1 (cntP_cons h2 (cntP_nil))))
        (fun h2 => LocC.root_cnt geo8 refl8 c4k1 (Q := [(m4_0, true), (m4_1, false)]) rfl rfl k4k1 true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z4k1 (fun y hy => by rw [LocC.El_congr (L := s4) (L' := s4k1) rfl]; exact hJ y hy) (cntP_cons h1 (cntP_cons h2 (cntP_nil)))))
      (fun h1 => (cnQ_split true m4_2 4 10 x J hl (by decide)).elim
        (fun h2 => (cnQ_split true m4_3 5 9 x J hl (by decide)).elim
          (fun h3 => LocC.root_cnt geo8 refl8 c4k2 (Q := [(m4_0, false), (m4_2, true), (m4_3, true)]) rfl rfl k4k2 true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z4k2 (fun y hy => by rw [LocC.El_congr (L := s4) (L' := s4k2) rfl]; exact hJ y hy) (cntP_cons h1 (cntP_cons h2 (cntP_cons h3 (cntP_nil)))))
          (fun h3 => LocC.root_cnt geo8 refl8 c4k3 (Q := [(m4_0, false), (m4_2, true), (m4_3, false)]) rfl rfl k4k3 true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z4k3 (fun y hy => by rw [LocC.El_congr (L := s4) (L' := s4k3) rfl]; exact hJ y hy) (cntP_cons h1 (cntP_cons h2 (cntP_cons h3 (cntP_nil))))))
        (fun h2 => (cnQ_split true m4_4 1 13 x J hl (by decide)).elim
          (fun h3 => (cnQ_split true m4_5 2 12 x J hl (by decide)).elim
            (fun h4 => LocC.root_cnt geo8 refl8 c4k4 (Q := [(m4_0, false), (m4_2, false), (m4_4, true), (m4_5, true)]) rfl rfl k4k4 true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z4k4 (fun y hy => by rw [LocC.El_congr (L := s4) (L' := s4k4) rfl]; exact hJ y hy) (cntP_cons h1 (cntP_cons h2 (cntP_cons h3 (cntP_cons h4 (cntP_nil))))))
            (fun h4 => LocC.root_cnt geo8 refl8 c4k5 (Q := [(m4_0, false), (m4_2, false), (m4_4, true), (m4_5, false)]) rfl rfl k4k5 true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z4k5 (fun y hy => by rw [LocC.El_congr (L := s4) (L' := s4k5) rfl]; exact hJ y hy) (cntP_cons h1 (cntP_cons h2 (cntP_cons h3 (cntP_cons h4 (cntP_nil)))))))
          (fun h3 => (cnQ_split true m4_6 4 10 x J hl (by decide)).elim
            (fun h4 => LocC.root_cnt geo8 refl8 c4k6 (Q := [(m4_0, false), (m4_2, false), (m4_4, false), (m4_6, true)]) rfl rfl k4k6 true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z4k6 (fun y hy => by rw [LocC.El_congr (L := s4) (L' := s4k6) rfl]; exact hJ y hy) (cntP_cons h1 (cntP_cons h2 (cntP_cons h3 (cntP_cons h4 (cntP_nil))))))
            (fun h4 => LocC.root_cnt geo8 refl8 c4k7 (Q := [(m4_0, false), (m4_2, false), (m4_4, false), (m4_6, false)]) rfl rfl k4k7 true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z4k7 (fun y hy => by rw [LocC.El_congr (L := s4) (L' := s4k7) rfl]; exact hJ y hy) (cntP_cons h1 (cntP_cons h2 (cntP_cons h3 (cntP_cons h4 (cntP_nil)))))))))
def q227 : List RI := [⟨282, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r227 : E.rootsT (s33.El false) q227 = true := by decide +kernel
theorem g227 : ∀ c, c ∈ q227.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := FC.gd_set facts geo8 num r227 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c33 false x T hl z33 hT
/-- the page functions of the roots in this file -/
def R18 : List Nat := q216.map RI.c ++ (q217.map RI.c ++ (q218.map RI.c ++ (q219.map RI.c ++ (q220.map RI.c ++ (q221.map RI.c ++ (q222.map RI.c ++ (q223.map RI.c ++ (q224.map RI.c ++ (q225.map RI.c ++ (q226.map RI.c ++ (q227.map RI.c)))))))))))
theorem G18 : ∀ c, c ∈ R18 → FC.Gd E (28, 1, 83880993) 15 208 c := mem_app g216 (mem_app g217 (mem_app g218 (mem_app g219 (mem_app g220 (mem_app g221 (mem_app g222 (mem_app g223 (mem_app g224 (mem_app g225 (mem_app g226 (g227)))))))))))
end BookCrossing.K8.Len.N15
