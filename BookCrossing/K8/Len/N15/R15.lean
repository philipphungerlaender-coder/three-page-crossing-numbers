import BookCrossing.K8.Len.N15.Cert
import BookCrossing.K8.Len.N15.S11
import BookCrossing.K8.Len.N15.S21
import BookCrossing.K8.Len.N15.S5
import BookCrossing.K8.Len.N15.S8
namespace BookCrossing.K8.Len.N15
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

def q180 : List RI := [⟨3522, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨3527, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨4242, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨4243, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨4244, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r180 : E.rootsT (s5.El true) q180 = true := by decide +kernel
theorem g180 : ∀ c, c ∈ q180.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := FC.gd_set facts geo8 num r180 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c5 true x T hl z5 hT
def q181 : List RI := [⟨4253, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨4260, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨4262, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨4326, [(28, 1, 83880993)], [((28, 1, 100863597), 4)]⟩, ⟨4327, [(28, 1, 83880993)], [((28, 1, 100863597), 4)]⟩]
theorem r181 : E.rootsT (s5.El true) q181 = true := by decide +kernel
theorem g181 : ∀ c, c ∈ q181.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := FC.gd_set facts geo8 num r181 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c5 true x T hl z5 hT
def q182 : List RI := [⟨4328, [(28, 1, 83880993)], [((28, 1, 100863597), 4)]⟩, ⟨4846, [(28, 1, 83880993)], [((28, 1, 100863597), 5)]⟩, ⟨4847, [(28, 1, 83880993)], [((28, 1, 100863597), 5)]⟩, ⟨4977, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨4980, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r182 : E.rootsT (s5.El true) q182 = true := by decide +kernel
theorem g182 : ∀ c, c ∈ q182.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := FC.gd_set facts geo8 num r182 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c5 true x T hl z5 hT
def q183 : List RI := [⟨4981, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨5058, [(28, 1, 83880993)], [((28, 1, 100863597), 4)]⟩, ⟨5331, [(28, 1, 83880993)], [((28, 1, 100863597), 5)]⟩, ⟨5332, [(28, 1, 83880993)], [((28, 1, 100863597), 5)]⟩, ⟨5333, [(28, 1, 83880993)], [((28, 1, 100863597), 5)]⟩]
theorem r183 : E.rootsT (s5.El true) q183 = true := by decide +kernel
theorem g183 : ∀ c, c ∈ q183.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := FC.gd_set facts geo8 num r183 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c5 true x T hl z5 hT
def q184 : List RI := [⟨5706, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨5709, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨5714, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨6305, [(28, 1, 83880993)], [((28, 1, 100863597), 5)]⟩]
theorem r184 : E.rootsT (s5.El true) q184 = true := by decide +kernel
theorem g184 : ∀ c, c ∈ q184.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := FC.gd_set facts geo8 num r184 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c5 true x T hl z5 hT
def q185 : List RI := [⟨27, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨28, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨29, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨35, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨132, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r185 : E.rootsT (s11.El false) q185 = true := by decide +kernel
theorem g185 : ∀ c, c ∈ q185.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := FC.gd_set facts geo8 num r185 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c11 false x T hl z11 hT
def q186 : List RI := [⟨133, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨134, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨2967, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r186 : E.rootsT (s11.El false) q186 = true := by decide +kernel
theorem g186 : ∀ c, c ∈ q186.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := FC.gd_set facts geo8 num r186 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c11 false x T hl z11 hT
def q187 : List RI := [⟨81, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨2029, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨2052, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨2268, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨4239, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r187 : E.rootsT (s11.El true) q187 = true := by decide +kernel
theorem g187 : ∀ c, c ∈ q187.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := FC.gd_set facts geo8 num r187 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c11 true x T hl z11 hT
def q188 : List RI := [⟨4455, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨5913, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r188 : E.rootsT (s11.El true) q188 = true := by decide +kernel
theorem g188 : ∀ c, c ∈ q188.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := FC.gd_set facts geo8 num r188 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c11 true x T hl z11 hT
def q189 : List RI := [⟨36, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨37, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨38, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r189 : E.rootsT (s21.El false) q189 = true := by decide +kernel
theorem g189 : ∀ c, c ∈ q189.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := FC.gd_set facts geo8 num r189 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c21 false x T hl z21 hT
def q190 : List RI := [⟨324, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨2511, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩, ⟨4698, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r190 : E.rootsT (s21.El true) q190 = true := by decide +kernel
theorem g190 : ∀ c, c ∈ q190.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := FC.gd_set facts geo8 num r190 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c21 true x T hl z21 hT
def q191 : List RI := [⟨39, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩]
theorem r191 : E.rootsT (s8.El false) q191 = true := by decide +kernel
theorem g191 : ∀ c, c ∈ q191.map RI.c → FC.Gd E (28, 1, 83880993) 15 208 c := fun c hc => by
  obtain rfl : c = 39 := by simpa [q191] using hc
  exact FC.gd_root (r := ⟨39, [(28, 1, 83880993)], [((28, 1, 100863597), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r191 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s8.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    (cnQ_split false m8_0 7 7 x J hl (by decide)).elim
      (fun h1 => LocC.root_cnt geo8 refl8 c8 (Q := [(m8_0, true)]) rfl rfl k8 false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z8 hJ (cntP_cons h1 (cntP_nil)))
      (fun h1 => (cnQ_split false m8_1 4 10 x J hl (by decide)).elim
        (fun h2 => LocC.root_cnt geo8 refl8 c8k1 (Q := [(m8_0, false), (m8_1, true)]) rfl rfl k8k1 false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z8k1 (fun y hy => by rw [LocC.El_congr (L := s8) (L' := s8k1) rfl]; exact hJ y hy) (cntP_cons h1 (cntP_cons h2 (cntP_nil))))
        (fun h2 => LocC.root_cnt geo8 refl8 c8k2 (Q := [(m8_0, false), (m8_1, false)]) rfl rfl k8k2 false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z8k2 (fun y hy => by rw [LocC.El_congr (L := s8) (L' := s8k2) rfl]; exact hJ y hy) (cntP_cons h1 (cntP_cons h2 (cntP_nil)))))
/-- the page functions of the roots in this file -/
def R15 : List Nat := q180.map RI.c ++ (q181.map RI.c ++ (q182.map RI.c ++ (q183.map RI.c ++ (q184.map RI.c ++ (q185.map RI.c ++ (q186.map RI.c ++ (q187.map RI.c ++ (q188.map RI.c ++ (q189.map RI.c ++ (q190.map RI.c ++ (q191.map RI.c)))))))))))
theorem G15 : ∀ c, c ∈ R15 → FC.Gd E (28, 1, 83880993) 15 208 c := mem_app g180 (mem_app g181 (mem_app g182 (mem_app g183 (mem_app g184 (mem_app g185 (mem_app g186 (mem_app g187 (mem_app g188 (mem_app g189 (mem_app g190 (g191)))))))))))
end BookCrossing.K8.Len.N15
