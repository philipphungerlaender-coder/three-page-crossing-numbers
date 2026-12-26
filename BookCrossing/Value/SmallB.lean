import BookCrossing.Value.Mirror
/-!
# Exactly one group with two vertices less, `m % 3 = n % 3 = 1`

`Coarse.small_a`: the small group belongs to the first part, `Coarse.small_b`: it belongs to the second part.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

section
variable {m n L a b k : Nat} {M0 : Int} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat}
theorem Coarse.small_a (h : Coarse L a b k M0 D sb sa) (h2 : ∃ c, c < 3 ∧ sl (ga sa) a c = 2) (hu : ∀ j, j < 3 → sl (gb sb) b j ≤ 1) {g : Int} (g1 : (b : Int) - 1 ≤ g) (g2 : 2 * (b : Int) - a - 2 ≤ g) :
    tri a (3 * a - m) * tri b (3 * b - n) ≤ 4 * crossings D + 4 * g := by
  have hm := h.hm
  have hn := h.hn
  have sT := sl_sum h.near.ga_lt a
  have T0 := sl_nonneg h.xa (by decide : 0 < 3)
  have T1 := sl_nonneg h.xa (by decide : 1 < 3)
  have T2 := sl_nonneg h.xa (by decide : 2 < 3)
  have sU := sl_sum (gb_lt sb) b
  have U0 := hu 0 (by decide)
  have U1 := hu 1 (by decide)
  have U2 := hu 2 (by decide)
  have V0 := sl_nonneg h.xb (by decide : 0 < 3)
  have V1 := sl_nonneg h.xb (by decide : 1 < 3)
  have V2 := sl_nonneg h.xb (by decide : 2 < 3)
  -- the mirror image
  have a' : ∀ i, i < 3 → sl (ga fun s => 6 - sa s) a i = sl (ga sa) a (2 - i) := fun i hi => by unfold sl; rw [mir_gsa h.near hi]
  have b' : ∀ j, j < 3 → sl (gb fun v => 6 - sb v) b j = sl (gb sb) b ((3 - j) % 3) := fun j hj => by unfold sl; rw [mir_gsb h.near hj]
  have a0 : sl (ga fun s => 6 - sa s) a 0 = sl (ga sa) a 2 := a' 0 (by decide)
  have a1 : sl (ga fun s => 6 - sa s) a 1 = sl (ga sa) a 1 := a' 1 (by decide)
  have a2 : sl (ga fun s => 6 - sa s) a 2 = sl (ga sa) a 0 := a' 2 (by decide)
  have b0 : sl (gb fun v => 6 - sb v) b 0 = sl (gb sb) b 0 := b' 0 (by decide)
  have b1 : sl (gb fun v => 6 - sb v) b 1 = sl (gb sb) b 2 := b' 1 (by decide)
  have b2 : sl (gb fun v => 6 - sb v) b 2 = sl (gb sb) b 1 := b' 2 (by decide)
  have hu' : ∀ j, j < 3 → sl (gb fun v => 6 - sb v) b j ≤ 1 := fun j hj => by rw [b' j hj]; exact hu _ (Nat.mod_lt _ (by decide))
  have cm := crossings_mir (D := D)
  obtain ⟨c, hc, ht⟩ := h2
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl
  · by_cases z0 : sl (gb sb) b 0 = 0
    · exact h.small_L hc ht (by omega : sl (ga sa) a 1 = 0) (by omega : sl (ga sa) a 2 = 0) hu z0 (by omega : sl (gb sb) b 1 = 1) (by omega : sl (gb sb) b 2 = 1) g1 g2
    by_cases z2 : sl (gb sb) b 2 = 0
    · exact h.small_0 hc ht (by omega : sl (ga sa) a 1 = 0) (by omega : sl (ga sa) a 2 = 0) hu z2 g1 g2
    · have := h.mir.small_L (c := 2) (by decide) (by omega) (by omega : sl (ga fun s => 6 - sa s) a 0 = 0) (by omega : sl (ga fun s => 6 - sa s) a 1 = 0) hu' (by omega) (by omega : sl (gb fun v => 6 - sb v) b 0 = 1) (by omega : sl (gb fun v => 6 - sb v) b 1 = 1) g1 g2
      rwa [cm] at this
  · by_cases z0 : sl (gb sb) b 1 = 0
    · exact h.small_L hc ht (by omega : sl (ga sa) a 2 = 0) (by omega : sl (ga sa) a 0 = 0) hu z0 (by omega : sl (gb sb) b 2 = 1) (by omega : sl (gb sb) b 0 = 1) g1 g2
    by_cases z2 : sl (gb sb) b 0 = 0
    · exact h.small_0 hc ht (by omega : sl (ga sa) a 2 = 0) (by omega : sl (ga sa) a 0 = 0) hu z2 g1 g2
    · have := h.mir.small_L (c := 1) (by decide) (by omega) (by omega : sl (ga fun s => 6 - sa s) a 2 = 0) (by omega : sl (ga fun s => 6 - sa s) a 0 = 0) hu' (by omega) (by omega : sl (gb fun v => 6 - sb v) b 2 = 1) (by omega : sl (gb fun v => 6 - sb v) b 0 = 1) g1 g2
      rwa [cm] at this
  · by_cases z0 : sl (gb sb) b 2 = 0
    · exact h.small_L hc ht (by omega : sl (ga sa) a 0 = 0) (by omega : sl (ga sa) a 1 = 0) hu z0 (by omega : sl (gb sb) b 0 = 1) (by omega : sl (gb sb) b 1 = 1) g1 g2
    by_cases z2 : sl (gb sb) b 1 = 0
    · exact h.small_0 hc ht (by omega : sl (ga sa) a 0 = 0) (by omega : sl (ga sa) a 1 = 0) hu z2 g1 g2
    · have := h.mir.small_L (c := 0) (by decide) (by omega) (by omega : sl (ga fun s => 6 - sa s) a 1 = 0) (by omega : sl (ga fun s => 6 - sa s) a 2 = 0) hu' (by omega) (by omega : sl (gb fun v => 6 - sb v) b 1 = 1) (by omega : sl (gb fun v => 6 - sb v) b 2 = 1) g1 g2
      rwa [cm] at this

theorem Coarse.small_b (h : Coarse L a b k M0 D sb sa) (h2 : ∃ c, c < 3 ∧ sl (gb sb) b c = 2) (ht : ∀ i, i < 3 → sl (ga sa) a i ≤ 1) {g : Int} (g1 : (a : Int) - 1 ≤ g) (g2 : 2 * (a : Int) - b - 2 ≤ g) :
    tri a (3 * a - m) * tri b (3 * b - n) ≤ 4 * crossings D + 4 * g := by
  have e : ∀ i, i < 3 → sl (ga (tsa sb)) b i = sl (gb sb) b ((i + 1) % 3) := fun i hi => by unfold sl; rw [tur_gsa h.near hi]
  have k := h.tur.small_a (by
    obtain ⟨c, hc, h2⟩ := h2
    refine ⟨(c + 2) % 3, Nat.mod_lt _ (by decide), ?_⟩
    rw [e _ (Nat.mod_lt _ (by decide)), (by omega : ((c + 2) % 3 + 1) % 3 = c)]; exact h2) (fun j hj => by unfold sl; rw [tur_gsb h.near]; exact ht j hj) g1 g2
  rw [crossings_tur h.near h.hI, Int.mul_comm] at k
  exact k

/-- the same with `dev` instead of `sl` -/
theorem Coarse.small_a' (h : Coarse L a b k M0 D sb sa) (h2 : ∃ c, c < 3 ∧ dev (ga sa) a c = -2) (hu : ∀ j, j < 3 → -1 ≤ dev (gb sb) b j) {g : Int} (g1 : (b : Int) - 1 ≤ g) (g2 : 2 * (b : Int) - a - 2 ≤ g) :
    tri a (3 * a - m) * tri b (3 * b - n) ≤ 4 * crossings D + 4 * g :=
  h.small_a (by obtain ⟨c, hc, h2⟩ := h2; exact ⟨c, hc, by rw [sl_dev]; omega⟩) (fun j hj => by have := hu j hj; rw [sl_dev]; omega) g1 g2
theorem Coarse.small_b' (h : Coarse L a b k M0 D sb sa) (h2 : ∃ c, c < 3 ∧ dev (gb sb) b c = -2) (ht : ∀ i, i < 3 → -1 ≤ dev (ga sa) a i) {g : Int} (g1 : (a : Int) - 1 ≤ g) (g2 : 2 * (a : Int) - b - 2 ≤ g) :
    tri a (3 * a - m) * tri b (3 * b - n) ≤ 4 * crossings D + 4 * g :=
  h.small_b (by obtain ⟨c, hc, h2⟩ := h2; exact ⟨c, hc, by rw [sl_dev]; omega⟩) (fun j hj => by have := ht j hj; rw [sl_dev]; omega) g1 g2
end
end BookCrossing.Stable
