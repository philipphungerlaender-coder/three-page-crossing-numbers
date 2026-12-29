import BookCrossing.K8.Len.N15.Cert
import BookCrossing.K8.Len.N15.S14
import BookCrossing.K8.Len.N15.S2
import BookCrossing.K8.Len.N15.S23
import BookCrossing.K8.Len.N15.S3
import BookCrossing.K8.Len.N15.S6
import BookCrossing.K8.Len.N15.S8
namespace BookCrossing.K8.Len.N15
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

def q192 : List RI := [⟨1053, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r192 : E.rootsT (s8.El true) q192 = true := by decide +kernel
theorem g192 : ∀ c, c ∈ q192.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := fun c hc => by
  obtain rfl : c = 1053 := by simpa [q192] using hc
  exact FC.gd_root (r := ⟨1053, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r192 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s8.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    (cnQ_split true m8_0 7 7 x J hl (by decide)).elim
      (fun h1 => LocC.root_cnt geo8 refl8 c8 (Q := [(m8_0, true)]) rfl rfl k8 true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z8 hJ (cntP_cons h1 (cntP_nil)))
      (fun h1 => (cnQ_split true m8_1 4 10 x J hl (by decide)).elim
        (fun h2 => LocC.root_cnt geo8 refl8 c8k1 (Q := [(m8_0, false), (m8_1, true)]) rfl rfl k8k1 true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z8k1 (fun y hy => by rw [LocC.El_congr (L := s8) (L' := s8k1) rfl]; exact hJ y hy) (cntP_cons h1 (cntP_cons h2 (cntP_nil))))
        (fun h2 => LocC.root_cnt geo8 refl8 c8k2 (Q := [(m8_0, false), (m8_1, false)]) rfl rfl k8k2 true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z8k2 (fun y hy => by rw [LocC.El_congr (L := s8) (L' := s8k2) rfl]; exact hJ y hy) (cntP_cons h1 (cntP_cons h2 (cntP_nil)))))
def q193 : List RI := [⟨40, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r193 : E.rootsT (s2.El false) q193 = true := by decide +kernel
theorem g193 : ∀ c, c ∈ q193.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := fun c hc => by
  obtain rfl : c = 40 := by simpa [q193] using hc
  exact FC.gd_root (r := ⟨40, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r193 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s2.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    (cnQ_split false m2_0 1 13 x J hl (by decide)).elim
      (fun h1 => (cnQ_split false m2_1 4 10 x J hl (by decide)).elim
        (fun h2 => (cnQ_split false m2_2 8 6 x J hl (by decide)).elim
          (fun h3 => LocC.root_cnt geo8 refl8 c2 (Q := [(m2_0, true), (m2_1, true), (m2_2, true)]) rfl rfl k2 false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z2 hJ (cntP_cons h1 (cntP_cons h2 (cntP_cons h3 (cntP_nil)))))
          (fun h3 => LocC.root_cnt geo8 refl8 c2k1 (Q := [(m2_0, true), (m2_1, true), (m2_2, false)]) rfl rfl k2k1 false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z2k1 (fun y hy => by rw [LocC.El_congr (L := s2) (L' := s2k1) rfl]; exact hJ y hy) (cntP_cons h1 (cntP_cons h2 (cntP_cons h3 (cntP_nil))))))
        (fun h2 => (cnQ_split false m2_3 4 10 x J hl (by decide)).elim
          (fun h3 => LocC.root_cnt geo8 refl8 c2k2 (Q := [(m2_0, true), (m2_1, false), (m2_3, true)]) rfl rfl k2k2 false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z2k2 (fun y hy => by rw [LocC.El_congr (L := s2) (L' := s2k2) rfl]; exact hJ y hy) (cntP_cons h1 (cntP_cons h2 (cntP_cons h3 (cntP_nil)))))
          (fun h3 => LocC.root_cnt geo8 refl8 c2k3 (Q := [(m2_0, true), (m2_1, false), (m2_3, false)]) rfl rfl k2k3 false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z2k3 (fun y hy => by rw [LocC.El_congr (L := s2) (L' := s2k3) rfl]; exact hJ y hy) (cntP_cons h1 (cntP_cons h2 (cntP_cons h3 (cntP_nil)))))))
      (fun h1 => (cnQ_split false m2_0 2 12 x J hl (by decide)).elim
        (fun h2 => (cnQ_split false m2_4 4 10 x J hl (by decide)).elim
          (fun h3 => (cnQ_split false m2_2 8 6 x J hl (by decide)).elim
            (fun h4 => LocC.root_cnt geo8 refl8 c2k4 (Q := [(m2_0, false), (m2_0, true), (m2_4, true), (m2_2, true)]) rfl rfl k2k4 false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z2k4 (fun y hy => by rw [LocC.El_congr (L := s2) (L' := s2k4) rfl]; exact hJ y hy) (cntP_cons h1 (cntP_cons h2 (cntP_cons h3 (cntP_cons h4 (cntP_nil))))))
            (fun h4 => LocC.root_cnt geo8 refl8 c2k5 (Q := [(m2_0, false), (m2_0, true), (m2_4, true), (m2_2, false)]) rfl rfl k2k5 false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z2k5 (fun y hy => by rw [LocC.El_congr (L := s2) (L' := s2k5) rfl]; exact hJ y hy) (cntP_cons h1 (cntP_cons h2 (cntP_cons h3 (cntP_cons h4 (cntP_nil)))))))
          (fun h3 => (cnQ_split false m2_5 1 13 x J hl (by decide)).elim
            (fun h4 => LocC.root_cnt geo8 refl8 c2k6 (Q := [(m2_0, false), (m2_0, true), (m2_4, false), (m2_5, true)]) rfl rfl k2k6 false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z2k6 (fun y hy => by rw [LocC.El_congr (L := s2) (L' := s2k6) rfl]; exact hJ y hy) (cntP_cons h1 (cntP_cons h2 (cntP_cons h3 (cntP_cons h4 (cntP_nil))))))
            (fun h4 => LocC.root_cnt geo8 refl8 c2k7 (Q := [(m2_0, false), (m2_0, true), (m2_4, false), (m2_5, false)]) rfl rfl k2k7 false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z2k7 (fun y hy => by rw [LocC.El_congr (L := s2) (L' := s2k7) rfl]; exact hJ y hy) (cntP_cons h1 (cntP_cons h2 (cntP_cons h3 (cntP_cons h4 (cntP_nil))))))))
        (fun h2 => (cnQ_split false m2_6 3 11 x J hl (by decide)).elim
          (fun h3 => LocC.root_cnt geo8 refl8 c2k8 (Q := [(m2_0, false), (m2_0, false), (m2_6, true)]) rfl rfl k2k8 false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z2k8 (fun y hy => by rw [LocC.El_congr (L := s2) (L' := s2k8) rfl]; exact hJ y hy) (cntP_cons h1 (cntP_cons h2 (cntP_cons h3 (cntP_nil)))))
          (fun h3 => LocC.root_cnt geo8 refl8 c2k9 (Q := [(m2_0, false), (m2_0, false), (m2_6, false)]) rfl rfl k2k9 false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z2k9 (fun y hy => by rw [LocC.El_congr (L := s2) (L' := s2k9) rfl]; exact hJ y hy) (cntP_cons h1 (cntP_cons h2 (cntP_cons h3 (cntP_nil)))))))
def q194 : List RI := [⟨41, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r194 : E.rootsT (s3.El false) q194 = true := by decide +kernel
theorem g194 : ∀ c, c ∈ q194.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := fun c hc => by
  obtain rfl : c = 41 := by simpa [q194] using hc
  exact FC.gd_root (r := ⟨41, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r194 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s3.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    (cnQ_split false m3_0 5 9 x J hl (by decide)).elim
      (fun h1 => (cnQ_split false m3_1 4 10 x J hl (by decide)).elim
        (fun h2 => (cnQ_split false m3_2 2 12 x J hl (by decide)).elim
          (fun h3 => LocC.root_cnt geo8 refl8 c3 (Q := [(m3_0, true), (m3_1, true), (m3_2, true)]) rfl rfl k3 false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z3 hJ (cntP_cons h1 (cntP_cons h2 (cntP_cons h3 (cntP_nil)))))
          (fun h3 => LocC.root_cnt geo8 refl8 c3k1 (Q := [(m3_0, true), (m3_1, true), (m3_2, false)]) rfl rfl k3k1 false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z3k1 (fun y hy => by rw [LocC.El_congr (L := s3) (L' := s3k1) rfl]; exact hJ y hy) (cntP_cons h1 (cntP_cons h2 (cntP_cons h3 (cntP_nil))))))
        (fun h2 => LocC.root_cnt geo8 refl8 c3k2 (Q := [(m3_0, true), (m3_1, false)]) rfl rfl k3k2 false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z3k2 (fun y hy => by rw [LocC.El_congr (L := s3) (L' := s3k2) rfl]; exact hJ y hy) (cntP_cons h1 (cntP_cons h2 (cntP_nil)))))
      (fun h1 => (cnQ_split false m3_3 10 4 x J hl (by decide)).elim
        (fun h2 => (cnQ_split false m3_4 1 13 x J hl (by decide)).elim
          (fun h3 => LocC.root_cnt geo8 refl8 c3k3 (Q := [(m3_0, false), (m3_3, true), (m3_4, true)]) rfl rfl k3k3 false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z3k3 (fun y hy => by rw [LocC.El_congr (L := s3) (L' := s3k3) rfl]; exact hJ y hy) (cntP_cons h1 (cntP_cons h2 (cntP_cons h3 (cntP_nil)))))
          (fun h3 => LocC.root_cnt geo8 refl8 c3k4 (Q := [(m3_0, false), (m3_3, true), (m3_4, false)]) rfl rfl k3k4 false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z3k4 (fun y hy => by rw [LocC.El_congr (L := s3) (L' := s3k4) rfl]; exact hJ y hy) (cntP_cons h1 (cntP_cons h2 (cntP_cons h3 (cntP_nil))))))
        (fun h2 => LocC.root_cnt geo8 refl8 c3k5 (Q := [(m3_0, false), (m3_3, false)]) rfl rfl k3k5 false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z3k5 (fun y hy => by rw [LocC.El_congr (L := s3) (L' := s3k5) rfl]; exact hJ y hy) (cntP_cons h1 (cntP_cons h2 (cntP_nil)))))
def q195 : List RI := [⟨5427, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r195 : E.rootsT (s3.El true) q195 = true := by decide +kernel
theorem g195 : ∀ c, c ∈ q195.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := fun c hc => by
  obtain rfl : c = 5427 := by simpa [q195] using hc
  exact FC.gd_root (r := ⟨5427, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r195 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s3.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    (cnQ_split true m3_0 5 9 x J hl (by decide)).elim
      (fun h1 => (cnQ_split true m3_1 4 10 x J hl (by decide)).elim
        (fun h2 => (cnQ_split true m3_2 2 12 x J hl (by decide)).elim
          (fun h3 => LocC.root_cnt geo8 refl8 c3 (Q := [(m3_0, true), (m3_1, true), (m3_2, true)]) rfl rfl k3 true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z3 hJ (cntP_cons h1 (cntP_cons h2 (cntP_cons h3 (cntP_nil)))))
          (fun h3 => LocC.root_cnt geo8 refl8 c3k1 (Q := [(m3_0, true), (m3_1, true), (m3_2, false)]) rfl rfl k3k1 true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z3k1 (fun y hy => by rw [LocC.El_congr (L := s3) (L' := s3k1) rfl]; exact hJ y hy) (cntP_cons h1 (cntP_cons h2 (cntP_cons h3 (cntP_nil))))))
        (fun h2 => LocC.root_cnt geo8 refl8 c3k2 (Q := [(m3_0, true), (m3_1, false)]) rfl rfl k3k2 true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z3k2 (fun y hy => by rw [LocC.El_congr (L := s3) (L' := s3k2) rfl]; exact hJ y hy) (cntP_cons h1 (cntP_cons h2 (cntP_nil)))))
      (fun h1 => (cnQ_split true m3_3 10 4 x J hl (by decide)).elim
        (fun h2 => (cnQ_split true m3_4 1 13 x J hl (by decide)).elim
          (fun h3 => LocC.root_cnt geo8 refl8 c3k3 (Q := [(m3_0, false), (m3_3, true), (m3_4, true)]) rfl rfl k3k3 true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z3k3 (fun y hy => by rw [LocC.El_congr (L := s3) (L' := s3k3) rfl]; exact hJ y hy) (cntP_cons h1 (cntP_cons h2 (cntP_cons h3 (cntP_nil)))))
          (fun h3 => LocC.root_cnt geo8 refl8 c3k4 (Q := [(m3_0, false), (m3_3, true), (m3_4, false)]) rfl rfl k3k4 true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z3k4 (fun y hy => by rw [LocC.El_congr (L := s3) (L' := s3k4) rfl]; exact hJ y hy) (cntP_cons h1 (cntP_cons h2 (cntP_cons h3 (cntP_nil))))))
        (fun h2 => LocC.root_cnt geo8 refl8 c3k5 (Q := [(m3_0, false), (m3_3, false)]) rfl rfl k3k5 true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z3k5 (fun y hy => by rw [LocC.El_congr (L := s3) (L' := s3k5) rfl]; exact hJ y hy) (cntP_cons h1 (cntP_cons h2 (cntP_nil)))))
def q196 : List RI := [⟨42, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨43, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨5147, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r196 : E.rootsT (s23.El false) q196 = true := by decide +kernel
theorem g196 : ∀ c, c ∈ q196.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := FC.gd_set facts geo8 num r196 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c23 false x T hl z23 hT
def q197 : List RI := [⟨1782, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨3969, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨6161, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r197 : E.rootsT (s23.El true) q197 = true := by decide +kernel
theorem g197 : ∀ c, c ∈ q197.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := FC.gd_set facts geo8 num r197 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c23 true x T hl z23 hT
def q198 : List RI := [⟨44, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r198 : E.rootsT (s14.El false) q198 = true := by decide +kernel
theorem g198 : ∀ c, c ∈ q198.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := fun c hc => by
  obtain rfl : c = 44 := by simpa [q198] using hc
  exact FC.gd_root (r := ⟨44, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r198 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s14.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c14 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z14 hJ
def q199 : List RI := [⟨6156, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r199 : E.rootsT (s14.El true) q199 = true := by decide +kernel
theorem g199 : ∀ c, c ∈ q199.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := fun c hc => by
  obtain rfl : c = 6156 := by simpa [q199] using hc
  exact FC.gd_root (r := ⟨6156, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r199 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s14.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c14 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z14 hJ
def q200 : List RI := [⟨974, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨975, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨976, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨977, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨984, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r200 : E.rootsT (s6.El false) q200 = true := by decide +kernel
theorem g200 : ∀ c, c ∈ q200.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := FC.gd_set facts geo8 num r200 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c6 false x T hl z6 hT
def q201 : List RI := [⟨996, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨1071, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨1073, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨3162, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨3163, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r201 : E.rootsT (s6.El false) q201 = true := by decide +kernel
theorem g201 : ∀ c, c ∈ q201.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := FC.gd_set facts geo8 num r201 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c6 false x T hl z6 hT
def q202 : List RI := [⟨3164, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨3168, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨3169, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨3170, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨3171, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r202 : E.rootsT (s6.El false) q202 = true := by decide +kernel
theorem g202 : ∀ c, c ∈ q202.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := FC.gd_set facts geo8 num r202 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c6 false x T hl z6 hT
def q203 : List RI := [⟨3173, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨3176, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨3177, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨3178, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨3179, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r203 : E.rootsT (s6.El false) q203 = true := by decide +kernel
theorem g203 : ∀ c, c ∈ q203.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := FC.gd_set facts geo8 num r203 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c6 false x T hl z6 hT
/-- the page functions of the roots in this file -/
def R16 : List Nat := q192.map RI.c ++ (q193.map RI.c ++ (q194.map RI.c ++ (q195.map RI.c ++ (q196.map RI.c ++ (q197.map RI.c ++ (q198.map RI.c ++ (q199.map RI.c ++ (q200.map RI.c ++ (q201.map RI.c ++ (q202.map RI.c ++ (q203.map RI.c)))))))))))
theorem G16 : ∀ c, c ∈ R16 → FC.Gd E (28, 1, 83880993) 15 208 c := mem_app g192 (mem_app g193 (mem_app g194 (mem_app g195 (mem_app g196 (mem_app g197 (mem_app g198 (mem_app g199 (mem_app g200 (mem_app g201 (mem_app g202 (g203)))))))))))
end BookCrossing.K8.Len.N15
