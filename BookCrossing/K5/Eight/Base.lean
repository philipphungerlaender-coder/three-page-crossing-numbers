import BookCrossing.Cyclic.Five
import BookCrossing.Cyclic.Sym
/-!
Lists of eight types of `K_{5,8}` with a fixed root. All other types are allowed, so no list of the root is needed.
-/
namespace BookCrossing.K5.Eight
open BookCrossing BookCrossing.Check BookCrossing.Cyclic BookCrossing.Cyclic.Five

/-- all types: every page function for every distance -/
def E5 : List (List Nat) := List.replicate 5 (List.range 243)
theorem E5_get {d : Nat} (hd : d < 5) : E5.getD d [] = List.range 243 := by
  have h : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl
/-- a certificate for the root with the page function `c0`: every list with seven other types has more than 10 crossings -/
structure Good (L : Loc5) (c0 : Nat) : Prop where
  ok : L.Ok c0
  n : L.n = 7
  E : L.E = E5
  k : L.k = 0
  P : L.P = []
  B : 2 * (L.K * (10 : Int)) + lsum (fun r : BookCrossing.Cyclic.LC => (r.g : Int) * (r.a * r.b)) L.G < L.B * L.n
theorem geo5 : Geo 5 := by decide +kernel
theorem refl5 : Refl 5 := by decide +kernel
theorem root {L : Loc5} {c0 : Nat} (h : Good L c0) (φ : Ty 5 → Ty 5) (hφ : ∀ y z, Ty.co (φ y) (φ z) = Ty.co y z) (x : Ty 5) (J : List (Ty 5)) (hl : J.length = 7)
    (hx : ∀ i, i < 5 → uncode c0 i = rel (φ x) i) : 10 < pairs (fun x y => (Ty.co x y : Int)) (x :: J) := by
  obtain ⟨t, -, h2⟩ := loc_case geo5 h.ok φ hφ x J (by rw [hl, h.n]) hx (fun _ => 0) 0 (Z := []) (fun p hp => by rw [h.P] at hp; cases hp) (fun s hs => by cases hs) (fun y _ =>
    ⟨L.O.getD (dist (φ x) (φ y)) 0 + code 5 (rel (φ y)), dist (φ x) (φ y), code 5 (rel (φ y)), ⟨dist_lt _ _, code 5 (rel (φ y)), by
      rw [h.E, E5_get (dist_lt _ _), List.getElem?_range (code_lt (rel_lt (φ y)))], rfl⟩, rfl, uncode_code (rel_lt (φ y)), by simp, fun s hs => by cases hs⟩)
  rw [h.k] at h2
  have h3 := h.B
  simp only [Int.natCast_zero, Int.zero_mul, Int.mul_zero, Int.add_zero] at h2
  rcases Int.lt_or_le 10 (pairs (fun x y => (Ty.co x y : Int)) (x :: J)) with h0 | h0
  · exact h0
  · exfalso
    have h5 : (L.K : Int) * pairs (fun x y => (Ty.co x y : Int)) (x :: J) ≤ L.K * 10 := Int.mul_le_mul_of_nonneg_left h0 (Int.natCast_nonneg _)
    omega
end BookCrossing.K5.Eight
