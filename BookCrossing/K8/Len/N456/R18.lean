import BookCrossing.K8.Len.N456.Cert
namespace BookCrossing.K8.Len.N456
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

def q216 : List RI := [5922, 5940, 5949, 6021, 6075].map fun c => ⟨c, [(6, 1, 2773922), (8, 1, 13314822), (10, 1, 18862664)], []⟩
theorem r216 : E.rootsT (fun _ => []) q216 = true := by decide +kernel
theorem g4_216 : ∀ c, c ∈ q216.map RI.c → FC.Gd E (6, 1, 2773921) 4 1 c := FC.gd_dead facts geo8 num4 r216 (by decide +kernel)
theorem g5_216 : ∀ c, c ∈ q216.map RI.c → FC.Gd E (8, 1, 13314821) 5 8 c := FC.gd_dead facts geo8 num5 r216 (by decide +kernel)
theorem g6_216 : ∀ c, c ∈ q216.map RI.c → FC.Gd E (10, 1, 18862663) 6 17 c := FC.gd_dead facts geo8 num6 r216 (by decide +kernel)
def q217 : List RI := [6084, 6102, 6111, 6156, 6165].map fun c => ⟨c, [(6, 1, 2773922), (8, 1, 13314822), (10, 1, 18862664)], []⟩
theorem r217 : E.rootsT (fun _ => []) q217 = true := by decide +kernel
theorem g4_217 : ∀ c, c ∈ q217.map RI.c → FC.Gd E (6, 1, 2773921) 4 1 c := FC.gd_dead facts geo8 num4 r217 (by decide +kernel)
theorem g5_217 : ∀ c, c ∈ q217.map RI.c → FC.Gd E (8, 1, 13314821) 5 8 c := FC.gd_dead facts geo8 num5 r217 (by decide +kernel)
theorem g6_217 : ∀ c, c ∈ q217.map RI.c → FC.Gd E (10, 1, 18862663) 6 17 c := FC.gd_dead facts geo8 num6 r217 (by decide +kernel)
def q218 : List RI := [6183, 6264, 6345, 6399].map fun c => ⟨c, [(6, 1, 2773922), (8, 1, 13314822), (10, 1, 18862664)], []⟩
theorem r218 : E.rootsT (fun _ => []) q218 = true := by decide +kernel
theorem g4_218 : ∀ c, c ∈ q218.map RI.c → FC.Gd E (6, 1, 2773921) 4 1 c := FC.gd_dead facts geo8 num4 r218 (by decide +kernel)
theorem g5_218 : ∀ c, c ∈ q218.map RI.c → FC.Gd E (8, 1, 13314821) 5 8 c := FC.gd_dead facts geo8 num5 r218 (by decide +kernel)
theorem g6_218 : ∀ c, c ∈ q218.map RI.c → FC.Gd E (10, 1, 18862663) 6 17 c := FC.gd_dead facts geo8 num6 r218 (by decide +kernel)
/-- the page functions of the roots in this file -/
def R18 : List Nat := q216.map RI.c ++ (q217.map RI.c ++ (q218.map RI.c))
theorem G4_18 : ∀ c, c ∈ R18 → FC.Gd E (6, 1, 2773921) 4 1 c := mem_app g4_216 (mem_app g4_217 (g4_218))
theorem G5_18 : ∀ c, c ∈ R18 → FC.Gd E (8, 1, 13314821) 5 8 c := mem_app g5_216 (mem_app g5_217 (g5_218))
theorem G6_18 : ∀ c, c ∈ R18 → FC.Gd E (10, 1, 18862663) 6 17 c := mem_app g6_216 (mem_app g6_217 (g6_218))
end BookCrossing.K8.Len.N456
