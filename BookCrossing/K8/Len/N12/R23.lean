import BookCrossing.K8.Len.N12.Cert
import BookCrossing.K8.Len.N12.S0
import BookCrossing.K8.Len.N12.S6
import BookCrossing.K8.Len.N12.S8
namespace BookCrossing.K8.Len.N12
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

def q276 : List RI := [⟨446, [(22, 1, 94284472)], [((22, 1, 107732024), 1)]⟩, ⟨1416, [(22, 1, 94284472)], [((22, 1, 107732024), 1)]⟩, ⟨1821, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩, ⟨2064, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩]
theorem r276 : E.rootsT (s6.El true) q276 = true := by decide +kernel
theorem g276 : ∀ c, c ∈ q276.map RI.c → FC.Gd E (22, 1, 94284472) 12 123 c := FC.gd_set facts geo8 num r276 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c6 true x T hl z6 hT
def q277 : List RI := [⟨3362, [(22, 1, 94284472)], [((22, 1, 107732024), 1)]⟩, ⟨3603, [(22, 1, 94284472)], [((22, 1, 107732024), 1)]⟩, ⟨3605, [(22, 1, 94284472)], [((22, 1, 107732024), 1)]⟩, ⟨4008, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩]
theorem r277 : E.rootsT (s6.El true) q277 = true := by decide +kernel
theorem g277 : ∀ c, c ∈ q277.map RI.c → FC.Gd E (22, 1, 94284472) 12 123 c := FC.gd_set facts geo8 num r277 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c6 true x T hl z6 hT
def q278 : List RI := [⟨4734, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩, ⟨5549, [(22, 1, 94284472)], [((22, 1, 107732024), 1)]⟩, ⟨5790, [(22, 1, 94284472)], [((22, 1, 107732024), 1)]⟩, ⟨5792, [(22, 1, 94284472)], [((22, 1, 107732024), 1)]⟩]
theorem r278 : E.rootsT (s6.El true) q278 = true := by decide +kernel
theorem g278 : ∀ c, c ∈ q278.map RI.c → FC.Gd E (22, 1, 94284472) 12 123 c := FC.gd_set facts geo8 num r278 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c6 true x T hl z6 hT
def q279 : List RI := [⟨362, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩, ⟨1095, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩, ⟨1096, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩, ⟨1104, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩]
theorem r279 : E.rootsT (s6.El false) q279 = true := by decide +kernel
theorem g279 : ∀ c, c ∈ q279.map RI.c → FC.Gd E (22, 1, 94284472) 12 123 c := FC.gd_set facts geo8 num r279 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c6 false x T hl z6 hT
def q280 : List RI := [⟨1128, [(22, 1, 94284472)], [((22, 1, 107732024), 7)]⟩, ⟨1129, [(22, 1, 94284472)], [((22, 1, 107732024), 7)]⟩, ⟨1130, [(22, 1, 94284472)], [((22, 1, 107732024), 7)]⟩, ⟨5490, [(22, 1, 94284472)], [((22, 1, 107732024), 7)]⟩]
theorem r280 : E.rootsT (s6.El false) q280 = true := by decide +kernel
theorem g280 : ∀ c, c ∈ q280.map RI.c → FC.Gd E (22, 1, 94284472) 12 123 c := FC.gd_set facts geo8 num r280 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c6 false x T hl z6 hT
def q281 : List RI := [⟨5494, [(22, 1, 94284472)], [((22, 1, 107732024), 7)]⟩, ⟨5495, [(22, 1, 94284472)], [((22, 1, 107732024), 7)]⟩, ⟨5503, [(22, 1, 94284472)], [((22, 1, 107732024), 7)]⟩, ⟨5504, [(22, 1, 94284472)], [((22, 1, 107732024), 7)]⟩]
theorem r281 : E.rootsT (s6.El false) q281 = true := by decide +kernel
theorem g281 : ∀ c, c ∈ q281.map RI.c → FC.Gd E (22, 1, 94284472) 12 123 c := FC.gd_set facts geo8 num r281 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c6 false x T hl z6 hT
def q282 : List RI := [⟨368, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩]
theorem r282 : E.rootsT (s0.El false) q282 = true := by decide +kernel
theorem g282 : ∀ c, c ∈ q282.map RI.c → FC.Gd E (22, 1, 94284472) 12 123 c := fun c hc => by
  obtain rfl : c = 368 := by simpa [q282] using hc
  exact FC.gd_root (r := ⟨368, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r282 (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ => LocC.root_case geo8 refl8 c0 rfl rfl false x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z0 fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this
def q283 : List RI := [⟨4332, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩, ⟨4334, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩]
theorem r283 : E.rootsT (s8.El true) q283 = true := by decide +kernel
theorem g283 : ∀ c, c ∈ q283.map RI.c → FC.Gd E (22, 1, 94284472) 12 123 c := FC.gd_set facts geo8 num r283 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c8 true x T hl z8 hT
def q284 : List RI := [⟨1131, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩, ⟨1132, [(22, 1, 94284472)], [((22, 1, 107732024), 0)]⟩]
theorem r284 : E.rootsT (s8.El false) q284 = true := by decide +kernel
theorem g284 : ∀ c, c ∈ q284.map RI.c → FC.Gd E (22, 1, 94284472) 12 123 c := FC.gd_set facts geo8 num r284 (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c8 false x T hl z8 hT
/-- the page functions of the roots in this file -/
def R23 : List Nat := q276.map RI.c ++ (q277.map RI.c ++ (q278.map RI.c ++ (q279.map RI.c ++ (q280.map RI.c ++ (q281.map RI.c ++ (q282.map RI.c ++ (q283.map RI.c ++ (q284.map RI.c))))))))
theorem G23 : ∀ c, c ∈ R23 → FC.Gd E (22, 1, 94284472) 12 123 c := mem_app g276 (mem_app g277 (mem_app g278 (mem_app g279 (mem_app g280 (mem_app g281 (mem_app g282 (mem_app g283 (g284))))))))
end BookCrossing.K8.Len.N12
