import BookCrossing.K8.Len.N9.Cert
import BookCrossing.K8.Len.N9.S11
import BookCrossing.K8.Len.N9.S2
import BookCrossing.K8.Len.N9.S25
import BookCrossing.K8.Len.N9.S37
import BookCrossing.K8.Len.N9.S4
import BookCrossing.K8.Len.N9.S40
import BookCrossing.K8.Len.N9.S43
import BookCrossing.K8.Len.N9.S46
namespace BookCrossing.K8.Len.N9
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

def q180 : List RI := [⟨4401, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r180 : E.rootsT (s46.El true) q180 = true := by decide +kernel
theorem g180 : ∀ c, c ∈ q180.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := fun c hc => by
  obtain rfl : c = 4401 := by simpa [q180] using hc
  exact FC.gd_root (r := ⟨4401, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r180 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s46.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c46 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z46 hJ
def q181 : List RI := [⟨85, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩, ⟨328, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r181 : E.rootsT (s37.El false) q181 = true := by decide +kernel
theorem g181 : ∀ c, c ∈ q181.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := FC.gd_set facts geo8 num r181 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c37 false x T hl z37 hT
def q182 : List RI := [⟨2943, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r182 : E.rootsT (s37.El true) q182 = true := by decide +kernel
theorem g182 : ∀ c, c ∈ q182.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := FC.gd_set facts geo8 num r182 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c37 true x T hl z37 hT
def q183 : List RI := [⟨94, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r183 : E.rootsT (s40.El false) q183 = true := by decide +kernel
theorem g183 : ∀ c, c ∈ q183.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := FC.gd_set facts geo8 num r183 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c40 false x T hl z40 hT
def q184 : List RI := [⟨107, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r184 : E.rootsT (s43.El false) q184 = true := by decide +kernel
theorem g184 : ∀ c, c ∈ q184.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := FC.gd_set facts geo8 num r184 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c43 false x T hl z43 hT
def q185 : List RI := [⟨6345, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r185 : E.rootsT (s43.El true) q185 = true := by decide +kernel
theorem g185 : ∀ c, c ∈ q185.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := FC.gd_set facts geo8 num r185 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c43 true x T hl z43 hT
def q186 : List RI := [⟨108, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r186 : E.rootsT (s25.El false) q186 = true := by decide +kernel
theorem g186 : ∀ c, c ∈ q186.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := FC.gd_set facts geo8 num r186 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c25 false x T hl z25 hT
def q187 : List RI := [⟨120, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r187 : E.rootsT (s11.El false) q187 = true := by decide +kernel
theorem g187 : ∀ c, c ∈ q187.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := FC.gd_set facts geo8 num r187 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c11 false x T hl z11 hT
def q188 : List RI := [⟨1080, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r188 : E.rootsT (s11.El true) q188 = true := by decide +kernel
theorem g188 : ∀ c, c ∈ q188.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := FC.gd_set facts geo8 num r188 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c11 true x T hl z11 hT
def q189 : List RI := [⟨122, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r189 : E.rootsT (s2.El false) q189 = true := by decide +kernel
theorem g189 : ∀ c, c ∈ q189.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := fun c hc => by
  obtain rfl : c = 122 := by simpa [q189] using hc
  exact FC.gd_root (r := ⟨122, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r189 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s2.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c2 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z2 hJ
def q190 : List RI := [⟨5454, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r190 : E.rootsT (s2.El true) q190 = true := by decide +kernel
theorem g190 : ∀ c, c ∈ q190.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := fun c hc => by
  obtain rfl : c = 5454 := by simpa [q190] using hc
  exact FC.gd_root (r := ⟨5454, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r190 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s2.El true (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c2 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z2 hJ
def q191 : List RI := [⟨125, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩]
theorem r191 : E.rootsT (s4.El false) q191 = true := by decide +kernel
theorem g191 : ∀ c, c ∈ q191.map RI.c → FC.Gd E (16, 1, 21157684) 9 61 c := fun c hc => by
  obtain rfl : c = 125 := by simpa [q191] using hc
  exact FC.gd_root (r := ⟨125, [(16, 1, 21157684)], [((16, 1, 28101436), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r191 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>
    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s4.El false (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
    LocC.root_case geo8 refl8 c4 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z4 hJ
/-- the page functions of the roots in this file -/
def R15 : List Nat := q180.map RI.c ++ (q181.map RI.c ++ (q182.map RI.c ++ (q183.map RI.c ++ (q184.map RI.c ++ (q185.map RI.c ++ (q186.map RI.c ++ (q187.map RI.c ++ (q188.map RI.c ++ (q189.map RI.c ++ (q190.map RI.c ++ (q191.map RI.c)))))))))))
theorem G15 : ∀ c, c ∈ R15 → FC.Gd E (16, 1, 21157684) 9 61 c := mem_app g180 (mem_app g181 (mem_app g182 (mem_app g183 (mem_app g184 (mem_app g185 (mem_app g186 (mem_app g187 (mem_app g188 (mem_app g189 (mem_app g190 (g191)))))))))))
end BookCrossing.K8.Len.N9
