import BookCrossing.Cyclic.RootStage
/-!
Two cases for the lists with a fixed root: all other types belong to a smaller set, or at least one of them does not. In the second case the certificate may contain a product with this condition.
-/
namespace BookCrossing.Cyclic
open BookCrossing BookCrossing.Check

/-- the packed values of the condition are at least 1 for all types that do not belong to the smaller set -/
noncomputable def LocC.spT (L L' : LocC) (p : LPr) : Bool :=
  allB (fun d => force (FC.bitL (L'.E.getD d [])) fun M => allX (fun i c => or (Nat.testBit M c) (Nat.ble 1 (dgt L.t p.A i))) (L.E.getD d []) (L.O.getD d 0)) 8
theorem LocC.spT_sound {L L' : LocC} {p : LPr} (h : L.spT L' p = true) {d k c : Nat} (hd : d < 8) (hk : (L.E.getD d [])[k]? = some c) (hc : c ∉ L'.E.getD d []) : 1 ≤ dgt L.t p.A (L.O.getD d 0 + k) := by
  have h1 := allB_sound h d hd
  rw [force_eq] at h1
  have h2 := allX_sound h1 k c hk
  rw [Bool.or_eq_true] at h2
  rcases h2 with h2 | h2
  · exact absurd (FC.bitL_sound h2) hc
  · exact Nat.le_of_ble_eq_true h2

theorem lsum_ge_one {ι : Type} {v : ι → Int} (h0 : ∀ y, 0 ≤ v y) : ∀ {J : List ι} {y : ι}, y ∈ J → 1 ≤ v y → 1 ≤ lsum v J
  | z :: J, y, h, h1 => by
    have h2 : 0 ≤ lsum v J := lsum_nonneg fun y _ => h0 y
    have h3 := h0 z
    simp only [lsum]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := lsum_ge_one h0 h h1; omega

/-- The case that some type does not belong to the lists of `L'`. The remaining case is the condition `hrec`. -/
theorem LocC.root_split (hG : Geo 8) (hR : Refl 8) {L L' : LocC} {c0 : Nat} (ho : L.Ok c0) {p : LPr} (hp : L.P = [p]) (h1 : p.k = 1) (hk : L.k = 0) (hs : L.spT L' p = true) (mi : Bool) (x : Ty 8) (J : List (Ty 8))
    (hc : code 8 (rel x) = bif mi then revc 8 c0 else c0) (hl : J.length = L.n) {B : Int}
    (hB : 2 * (L.K * B) + lsum (fun r : LC => (r.g : Int) * (r.a * r.b)) L.G < L.B * L.n) (hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ L.El mi (dist x y))
    (hrec : (∀ y, y ∈ J → code 8 (rel y) ∈ L'.El mi (dist x y)) → B < pairs (fun x y => (Ty.co x y : Int)) (x :: J)) : B < pairs (fun x y => (Ty.co x y : Int)) (x :: J) := by
  by_cases hall : ∀ y, y ∈ J → code 8 (rel y) ∈ L'.El mi (dist x y)
  · exact hrec hall
  obtain ⟨y0, hy0, hn0⟩ : ∃ y, y ∈ J ∧ code 8 (rel y) ∉ L'.El mi (dist x y) := by
    apply Classical.byContradiction; intro h; apply hall; intro y hy
    apply Classical.byContradiction; intro h'; exact h ⟨y, hy, h'⟩
  let v : Ty 8 → Int := fun y => if code 8 (rel y) ∈ L'.El mi (dist x y) then 0 else 1
  have v0 : ∀ y, 0 ≤ v y := fun y => by show 0 ≤ ite _ _ _; split <;> decide
  have v1 : 1 ≤ lsum v J := lsum_ge_one v0 hy0 (by show 1 ≤ ite _ _ _; rw [ite_eq_right hn0]; exact Int.le_refl _)
  have fin : ∀ φ : Ty 8 → Ty 8, (∀ y z, Ty.co (φ y) (φ z) = Ty.co y z) → (∀ i, i < 8 → uncode c0 i = rel (φ x) i) →
      (∀ y, y ∈ J → ∃ c, c ∈ L.E.getD (dist (φ x) (φ y)) [] ∧ (∀ i, i < 8 → uncode c i = rel (φ y) i) ∧ (c ∈ L'.E.getD (dist (φ x) (φ y)) [] → code 8 (rel y) ∈ L'.El mi (dist x y))) → B < pairs (fun x y => (Ty.co x y : Int)) (x :: J) := fun φ hφ hx h => by
    obtain ⟨t, _, h2⟩ := loc_case hG ho φ hφ x J hl hx (fun _ => 0) 0 (Z := [(p, v)]) (fun q h' => by rw [hp] at h'; rw [List.mem_singleton.mp h']; exact ⟨v, List.mem_singleton.mpr rfl⟩)
      (fun s h' => by rw [List.mem_singleton.mp h', h1]; exact v1) fun y hy => by
      obtain ⟨c, h3, h4, h6⟩ := h y hy
      obtain ⟨k, h5⟩ := List.mem_iff_getElem?.mp h3
      refine ⟨L.O.getD (dist (φ x) (φ y)) 0 + k, dist (φ x) (φ y), c, ⟨dist_lt _ _, k, h5, rfl⟩, rfl, h4, by rw [Nat.zero_mul]; exact Int.le_refl _, fun s h' => ?_⟩
      rw [List.mem_singleton.mp h']
      show ite _ _ _ ≤ _
      by_cases h7 : code 8 (rel y) ∈ L'.El mi (dist x y)
      · rw [ite_eq_left h7]; exact Int.natCast_nonneg _
      · rw [ite_eq_right h7]
        have h9 := spT_sound hs (dist_lt _ _) h5 fun h8 => h7 (h6 h8)
        show (1 : Int) ≤ (dgt L.t p.A (L.O.getD (dist (φ x) (φ y)) 0 + k) : Int)
        omega
    rw [hk] at h2
    rcases Int.lt_or_le B (pairs (fun x y => (Ty.co x y : Int)) (x :: J)) with h0 | h0
    · exact h0
    · exfalso
      have h5 : (L.K : Int) * pairs (fun x y => (Ty.co x y : Int)) (x :: J) ≤ L.K * B := Int.mul_le_mul_of_nonneg_left h0 (Int.natCast_nonneg _)
      have h6 : 2 * (((0 : Nat) : Int) * t) = 0 := by simp
      omega
  cases mi with
  | false =>
    have hc : code 8 (rel x) = c0 := hc
    exact fin (fun y => y) (fun _ _ => rfl) (fun i hi => by rw [← hc]; exact uncode_code (rel_lt x) i hi) fun y hy => ⟨_, hJ y hy, fun i hi => uncode_code (rel_lt y) i hi, fun h => h⟩
  | true =>
    have hc : code 8 (rel x) = revc 8 c0 := hc
    refine fin rf (co_rf hG hR) (fun i hi => ?_) fun y hy => ?_
    · rw [rel_rf x i hi, ← uncode_code (rel_lt x) (8 - 1 - i) (by omega), hc]
      show _ = uncode (code 8 fun i => uncode c0 (8 - 1 - i)) (8 - 1 - i)
      rw [uncode_code (fun i _ => uncode_lt _ _) _ (by omega), show 8 - 1 - (8 - 1 - i) = i by omega]
    · have h1 : code 8 (rel y) ∈ (L.E.getD ((8 - dist x y) % 8) []).map (revc 8) := hJ y hy
      obtain ⟨c, h2, h3⟩ := List.mem_map.mp h1
      refine ⟨c, by rw [dist_rf]; exact h2, fun i hi => ?_, fun h4 => ?_⟩
      · rw [rel_rf y i hi, ← uncode_code (rel_lt y) (8 - 1 - i) (by omega), ← h3]
        show _ = uncode (code 8 fun i => uncode c (8 - 1 - i)) (8 - 1 - i)
        rw [uncode_code (fun i _ => uncode_lt _ _) _ (by omega), show 8 - 1 - (8 - 1 - i) = i by omega]
      · rw [dist_rf] at h4
        show code 8 (rel y) ∈ (L'.E.getD ((8 - dist x y) % 8) []).map (revc 8)
        rw [← h3]; exact List.mem_map_of_mem h4
end BookCrossing.Cyclic
