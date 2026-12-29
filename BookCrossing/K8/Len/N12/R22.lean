import BookCrossing.K8.Len.N12.Cert
import BookCrossing.K8.Len.N12.S11
import BookCrossing.K8.Len.N12.S2
import BookCrossing.K8.Len.N12.S4
namespace BookCrossing.K8.Len.N12
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

def q264 : List RI := [⟨41, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩]
theorem r264 : E.rootsT (s4.El false) q264 = true := by decide +kernel
theorem g264 : ∀ c, c ∈ q264.map RI.c → FC.Gd E (22, 1, 94284472) 12 123 c := fun c hc => by
  obtain rfl : c = 41 := by simpa [q264] using hc
  exact FC.gd_root (r := ⟨41, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r264 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ => LocC.root_case geo8 refl8 c4 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z4 fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
def q265 : List RI := [⟨5427, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩]
theorem r265 : E.rootsT (s4.El true) q265 = true := by decide +kernel
theorem g265 : ∀ c, c ∈ q265.map RI.c → FC.Gd E (22, 1, 94284472) 12 123 c := fun c hc => by
  obtain rfl : c = 5427 := by simpa [q265] using hc
  exact FC.gd_root (r := ⟨5427, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r265 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ => LocC.root_case geo8 refl8 c4 rfl rfl true x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z4 fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
def q266 : List RI := [⟨42, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩, ⟨43, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩, ⟨117, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩, ⟨118, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩]
theorem r266 : E.rootsT (s2.El false) q266 = true := by decide +kernel
theorem g266 : ∀ c, c ∈ q266.map RI.c → FC.Gd E (22, 1, 94284472) 12 123 c := FC.gd_set facts geo8 num r266 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c2 false x T hl z2 hT
def q267 : List RI := [⟨119, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩, ⟨125, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩, ⟨2230, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩, ⟨2304, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩]
theorem r267 : E.rootsT (s2.El false) q267 = true := by decide +kernel
theorem g267 : ∀ c, c ∈ q267.map RI.c → FC.Gd E (22, 1, 94284472) 12 123 c := FC.gd_set facts geo8 num r267 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c2 false x T hl z2 hT
def q268 : List RI := [⟨4416, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩, ⟨4417, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩, ⟨4491, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩, ⟨4492, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩]
theorem r268 : E.rootsT (s2.El false) q268 = true := by decide +kernel
theorem g268 : ∀ c, c ∈ q268.map RI.c → FC.Gd E (22, 1, 94284472) 12 123 c := FC.gd_set facts geo8 num r268 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c2 false x T hl z2 hT
def q269 : List RI := [⟨4493, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩, ⟨5949, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩]
theorem r269 : E.rootsT (s2.El false) q269 = true := by decide +kernel
theorem g269 : ∀ c, c ∈ q269.map RI.c → FC.Gd E (22, 1, 94284472) 12 123 c := FC.gd_set facts geo8 num r269 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c2 false x T hl z2 hT
def q270 : List RI := [⟨351, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩, ⟨352, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩, ⟨353, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩, ⟨359, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩]
theorem r270 : E.rootsT (s2.El true) q270 = true := by decide +kernel
theorem g270 : ∀ c, c ∈ q270.map RI.c → FC.Gd E (22, 1, 94284472) 12 123 c := FC.gd_set facts geo8 num r270 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c2 true x T hl z2 hT
def q271 : List RI := [⟨1782, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩, ⟨1784, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩, ⟨2538, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩, ⟨2540, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩]
theorem r271 : E.rootsT (s2.El true) q271 = true := by decide +kernel
theorem g271 : ∀ c, c ∈ q271.map RI.c → FC.Gd E (22, 1, 94284472) 12 123 c := FC.gd_set facts geo8 num r271 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c2 true x T hl z2 hT
def q272 : List RI := [⟨3969, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩, ⟨3970, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩, ⟨3971, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩, ⟨4725, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩]
theorem r272 : E.rootsT (s2.El true) q272 = true := by decide +kernel
theorem g272 : ∀ c, c ∈ q272.map RI.c → FC.Gd E (22, 1, 94284472) 12 123 c := FC.gd_set facts geo8 num r272 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c2 true x T hl z2 hT
def q273 : List RI := [⟨4727, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩, ⟨6183, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩]
theorem r273 : E.rootsT (s2.El true) q273 = true := by decide +kernel
theorem g273 : ∀ c, c ∈ q273.map RI.c → FC.Gd E (22, 1, 94284472) 12 123 c := FC.gd_set facts geo8 num r273 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c2 true x T hl z2 hT
def q274 : List RI := [⟨44, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩]
theorem r274 : E.rootsT (s11.El false) q274 = true := by decide +kernel
theorem g274 : ∀ c, c ∈ q274.map RI.c → FC.Gd E (22, 1, 94284472) 12 123 c := FC.gd_set facts geo8 num r274 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c11 false x T hl z11 hT
def q275 : List RI := [⟨6156, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩]
theorem r275 : E.rootsT (s11.El true) q275 = true := by decide +kernel
theorem g275 : ∀ c, c ∈ q275.map RI.c → FC.Gd E (22, 1, 94284472) 12 123 c := FC.gd_set facts geo8 num r275 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c11 true x T hl z11 hT
/-- the page functions of the roots in this file -/
def R22 : List Nat := q264.map RI.c ++ (q265.map RI.c ++ (q266.map RI.c ++ (q267.map RI.c ++ (q268.map RI.c ++ (q269.map RI.c ++ (q270.map RI.c ++ (q271.map RI.c ++ (q272.map RI.c ++ (q273.map RI.c ++ (q274.map RI.c ++ (q275.map RI.c)))))))))))
theorem G22 : ∀ c, c ∈ R22 → FC.Gd E (22, 1, 94284472) 12 123 c := mem_app g264 (mem_app g265 (mem_app g266 (mem_app g267 (mem_app g268 (mem_app g269 (mem_app g270 (mem_app g271 (mem_app g272 (mem_app g273 (mem_app g274 (g275)))))))))))
end BookCrossing.K8.Len.N12
