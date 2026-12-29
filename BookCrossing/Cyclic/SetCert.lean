import BookCrossing.Cyclic.LocTest
import BookCrossing.Cyclic.Sym
/-!
Certificates for a set of types: every list of `n` types that belong to the set has many crossings. No type of the list is fixed.
The data are those of `LocC` without products. The set is given by its page functions for every distance from some gap, so it may be rotated, and it may also be reflected.
-/
namespace BookCrossing.Cyclic
open BookCrossing BookCrossing.Check
open BookCrossing.Num (sumN sumN_congr)

namespace LocC
variable (L : LocC)
/-- all inequalities of a certificate for a set -/
structure OkS (L : LocC) : Prop where
  p : L.P = []
  sh : ∀ r, r ∈ L.G → r.a = r.b ∨ r.a = r.b + 1
  pair : ∀ i d c i' d' c', L.At i d c → L.At i' d' c' → L.frm i i' + (L.h i + L.h i') ≤ L.K * ((⟨d, c, []⟩ : Ent).cr 8 ⟨d', c', []⟩ : Int)
  one : ∀ i d c, L.At i d c → L.frm i i + L.lin i + L.B ≤ 2 * (((L.n : Int) - 1) * L.h i)
variable {L}
/-- the bound for a list of types of the set; the function `ix` gives the index of a type -/
theorem set_bound (ho : L.OkS) {ι : Type} (J : List ι) (co : ι → ι → Int) (ix : ι → Nat) (ds cs : ι → Nat) (hl : J.length = L.n)
    (hat : ∀ y, y ∈ J → L.At (ix y) (ds y) (cs y)) (hco : ∀ y, y ∈ J → ∀ z, z ∈ J → co y z = ((⟨ds y, cs y, []⟩ : Ent).cr 8 ⟨ds z, cs z, []⟩ : Int)) :
    L.B * L.n ≤ 2 * (L.K * pairs co J) + lsum (fun r : LC => (r.g : Int) * (r.a * r.b)) L.G := by
  have h := loc_gen J co (fun _ => 0) (fun _ => 0) (fun y => L.h (ix y)) (fun y z => L.frm (ix y) (ix z)) (fun y => L.lin (ix y)) L.K 0 L.B (lsum (fun r : LC => (r.g : Int) * (r.a * r.b)) L.G)
    (fun y z => frm_symm _ _) ?_ (fun y hy z hz => ?_) (fun y hy => ?_)
  · rw [hl, lsum_const] at h
    simp only [Int.zero_mul, Int.mul_zero, Int.add_zero] at h; exact h
  · let G : List (Coo ι) := L.G.map fun r => ⟨r.g, r.a, r.b, fun y => L.val r (ix y)⟩
    have hG : ∀ r, r ∈ G → 0 ≤ r.g ∧ (r.a = r.b ∨ r.a = r.b + 1) := fun r hr => by
      obtain ⟨s, h1, h2⟩ := List.mem_map.mp hr
      subst h2
      exact ⟨Int.natCast_nonneg _, ho.sh s h1⟩
    have g6 : 0 ≤ lsum (fun r : Coo ι => r.g * (lsum r.x J * lsum r.x J) + (r.g * ((r.a + r.b) * lsum r.x J) + r.g * (r.a * r.b))) G := lsum_nonneg fun r hr => by
      obtain ⟨h1, h2⟩ := hG r hr
      have h3 := Int.mul_nonneg h1 (near_prod (lsum r.x J) r.a r.b h2)
      have e : r.g * ((lsum r.x J + r.a) * (lsum r.x J + r.b)) = r.g * (lsum r.x J * lsum r.x J) + (r.g * ((r.a + r.b) * lsum r.x J) + r.g * (r.a * r.b)) := by grind
      rw [e] at h3; exact h3
    rw [lsum_add (fun r : Coo ι => r.g * (lsum r.x J * lsum r.x J)), lsum_add (fun r : Coo ι => r.g * ((r.a + r.b) * lsum r.x J)), ← dsum_coo, ← lsum_coo] at g6
    have e1 : dsum (fun y z => L.frm (ix y) (ix z)) J = dsum (fun y z => lsum (fun r : Coo ι => r.g * (r.x y * r.x z)) G) J := by
      unfold frm dsum
      apply lsum_ext; intro y; apply lsum_ext; intro z
      show _ = lsum _ (L.G.map _)
      rw [lsum_map, ho.p]
      show _ + 0 = _
      rw [Int.add_zero]
    have e2 : lsum (fun y => L.lin (ix y)) J = lsum (fun y => lsum (fun r : Coo ι => r.g * ((r.a + r.b) * r.x y)) G) J := by
      unfold lin
      apply lsum_ext; intro y
      show _ = lsum _ (L.G.map _)
      rw [lsum_map, ho.p]
      show _ + 0 = _
      rw [Int.add_zero]
    have e3 : lsum (fun r : Coo ι => r.g * (r.a * r.b)) G = lsum (fun r : LC => (r.g : Int) * (r.a * r.b)) L.G := lsum_map _ _ _
    rw [e3] at g6
    show 0 ≤ dsum (fun y z => L.frm (ix y) (ix z)) J + lsum (fun y => L.lin (ix y)) J + _
    rw [e1, e2]; omega
  · rw [hco y hy z hz]; exact ho.pair _ _ _ _ _ _ (hat y hy) (hat z hz)
  · rw [hl]; have := ho.one _ _ _ (hat y hy); simpa using this

/-- Every list of `n` types that belong to the set has more than `B` crossings. The gap of `x` is the first gap of the set, and `mi` tells whether the set is reflected. -/
theorem set_case (hG : Geo 8) (hR : Refl 8) (ho : L.OkS) (mi : Bool) (x : Ty 8) (T : List (Ty 8)) (hl : T.length = L.n) {B : Int}
    (hB : 2 * (L.K * B) + lsum (fun r : LC => (r.g : Int) * (r.a * r.b)) L.G < L.B * L.n) (hT : ∀ y, y ∈ T → code 8 (rel y) ∈ L.El mi (dist x y)) :
    B < pairs (fun x y => (Ty.co x y : Int)) T := by
  -- the certificate for a list after the identity or the reflection
  have fin : ∀ φ : Ty 8 → Ty 8, (∀ y z, Ty.co (φ y) (φ z) = Ty.co y z) → (∀ y, y ∈ T → ∃ c, c ∈ L.E.getD (dist (φ x) (φ y)) [] ∧ ∀ i, i < 8 → uncode c i = rel (φ y) i) → B < pairs (fun x y => (Ty.co x y : Int)) T := fun φ hφ h => by
    have h1 : ∀ y, ∃ a : Nat × Nat, y ∈ T → L.At a.1 (dist (φ x) (φ y)) a.2 ∧ ∀ i, i < 8 → uncode a.2 i = rel (φ y) i := by
      intro y
      by_cases hy : y ∈ T
      · obtain ⟨c, h2, h3⟩ := h y hy
        obtain ⟨k, h4⟩ := List.mem_iff_getElem?.mp h2
        exact ⟨(L.O.getD (dist (φ x) (φ y)) 0 + k, c), fun _ => ⟨⟨dist_lt _ _, k, h4, rfl⟩, h3⟩⟩
      · exact ⟨(0, 0), fun h' => absurd h' hy⟩
    obtain ⟨F, hF⟩ := Classical.axiomOfChoice h1
    have b := set_bound ho T (fun y z => (Ty.co y z : Int)) (fun y => (F y).1) (fun y => dist (φ x) (φ y)) (fun y => (F y).2) hl (fun y hy => (hF y hy).1) fun y hy z hz => by
      congr 1
      show _ = crT 8 (dist (φ x) (φ y)) (uncode (F y).2) (dist (φ x) (φ z)) (uncode (F z).2)
      rw [crT_congr _ _ (hF y hy).2 (hF z hz).2, ← hφ y z]
      exact co_crT hG (φ x) (φ y) (φ z)
    rcases Int.lt_or_le B (pairs (fun x y => (Ty.co x y : Int)) T) with h0 | h0
    · exact h0
    · exfalso
      have h5 : (L.K : Int) * pairs (fun x y => (Ty.co x y : Int)) T ≤ L.K * B := Int.mul_le_mul_of_nonneg_left h0 (Int.natCast_nonneg _)
      omega
  cases mi with
  | false => exact fin (fun y => y) (fun _ _ => rfl) fun y hy => ⟨_, hT y hy, fun i hi => uncode_code (rel_lt y) i hi⟩
  | true =>
    refine fin rf (co_rf hG hR) fun y hy => ?_
    have h1 : code 8 (rel y) ∈ (L.E.getD ((8 - dist x y) % 8) []).map (revc 8) := hT y hy
    obtain ⟨c, h2, h3⟩ := List.mem_map.mp h1
    refine ⟨c, by rw [dist_rf]; exact h2, fun i hi => ?_⟩
    rw [rel_rf y i hi, ← uncode_code (rel_lt y) (8 - 1 - i) (by omega), ← h3]
    show _ = uncode (code 8 fun i => uncode c (8 - 1 - i)) (8 - 1 - i)
    rw [uncode_code (fun i _ => uncode_lt _ _) _ (by omega), show 8 - 1 - (8 - 1 - i) = i by omega]
end LocC
end BookCrossing.Cyclic
