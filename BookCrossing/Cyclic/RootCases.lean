import BookCrossing.Cyclic.RootStage
import BookCrossing.Cyclic.Cases
/-!
Several cases for the lists with a fixed root: for a set of types a list has at most `k` or at least `k + 1` elements in the set. The certificate of a case may contain products with the conditions of this case.
-/
namespace BookCrossing.Cyclic
open BookCrossing BookCrossing.Check

theorem revc_revc {c : Nat} (h : c < 3 ^ 8) : revc 8 (revc 8 c) = c := by
  have h1 : revc 8 (revc 8 c) = code 8 (uncode c) := by
    unfold revc
    refine code_congr fun i hi => ?_
    rw [uncode_code (fun i _ => uncode_lt _ _) _ (by omega), show 8 - 1 - (8 - 1 - i) = i by omega]
  rw [h1, code_uncode, Nat.mod_eq_of_lt h]

/-- all types whose page functions belong to a list for their distance from the root -/
noncomputable def sB (A : List (List Nat)) (d c : Nat) : Bool := Nat.testBit (FC.bitL (A.getD d [])) c
/-- the same set after a reflection, if `mi` is true -/
def mir (mi : Bool) (q : Nat → Nat → Bool) (d c : Nat) : Bool := bif mi then q ((8 - d) % 8) (revc 8 c) else q d c
/-- the set of a condition, or its complement -/
noncomputable def cnQ (mi : Bool) (s : List (List Nat) × Bool) : Nat → Nat → Bool := bif s.2 then cpl (mir mi (sB s.1)) else mir mi (sB s.1)
/-- the two cases -/
theorem cnQ_split (mi : Bool) (A : List (List Nat)) (k k' : Nat) (x : Ty 8) (J : List (Ty 8)) {n : Nat} (hl : J.length + 1 = n) (hk : k + k' + 1 = n) : Cnt (cnQ mi (A, true)) x J k' ∨ Cnt (cnQ mi (A, false)) x J (k + 1) :=
  cnt_split (mir mi (sB A)) k k' x J hl hk
/-- the packed values of the conditions are at least 1 on the sets -/
noncomputable def LocC.cnT (L : LocC) (Q : List (List (List Nat) × Bool)) : Bool :=
  allL (fun s : LPr × (List (List Nat) × Bool) => allB (fun d => force (FC.bitL (s.2.1.getD d [])) fun M =>
    allX (fun i c => and (Nat.blt c 6561) (or (bif s.2.2 then Nat.testBit M c else !Nat.testBit M c) (Nat.ble 1 (dgt L.t s.1.A i)))) (L.E.getD d []) (L.O.getD d 0)) 8) (L.P.zip Q)
theorem LocC.cnT_sound {L : LocC} {Q : List (List (List Nat) × Bool)} (h : L.cnT Q = true) {s : LPr × (List (List Nat) × Bool)} (hs : s ∈ L.P.zip Q) (mi : Bool) {d d' k c : Nat} (hd' : d' = bif mi then (8 - d) % 8 else d) (hd : d' < 8)
    (hk : (L.E.getD d' [])[k]? = some c) (hq : cnQ mi s.2 d (bif mi then revc 8 c else c) = true) : 1 ≤ dgt L.t s.1.A (L.O.getD d' 0 + k) := by
  have h1 := allB_sound (allL_sound h s hs) _ hd
  rw [force_eq] at h1
  have h2 := allX_sound h1 k c hk
  rw [Bool.and_eq_true, Bool.or_eq_true] at h2
  obtain ⟨h3, h2⟩ := h2
  have h3 : c < 3 ^ 8 := Nat.le_of_ble_eq_true h3
  rcases h2 with h2 | h2
  · exfalso
    have e1 : cnQ mi s.2 d (bif mi then revc 8 c else c) = bif s.2.2 then !Nat.testBit (FC.bitL (s.2.1.getD d' [])) c else Nat.testBit (FC.bitL (s.2.1.getD d' [])) c := by
      subst hd'
      cases mi <;> cases h5 : s.2.2 <;> simp [cnQ, h5, mir, cpl, sB, revc_revc h3]
    rw [e1] at hq
    cases h5 : s.2.2 <;> rw [h5] at h2 hq <;> simp_all
  · exact Nat.le_of_ble_eq_true h2
theorem cntP_map {f : List (List Nat) × Bool → Nat → Nat → Bool} {x : Ty 8} {J : List (Ty 8)} : ∀ {P : List LPr} {Q : List (List (List Nat) × Bool)}, CntP x J P (Q.map f) → ∀ s, s ∈ P.zip Q → Cnt (f s.2) x J s.1.k
  | [], _, _, s, h => absurd h (by simp)
  | _ :: _, [], _, s, h => absurd h (by simp)
  | p :: P, q :: Q, h, s, hs => by
    rw [List.zip_cons_cons] at hs
    rcases List.mem_cons.mp hs with h1 | h1
    · subst h1; exact h.1
    · exact cntP_map h.2 s h1
theorem cntP_nil {x : Ty 8} {J : List (Ty 8)} : CntP x J [] [] := trivial
theorem cntP_cons {x : Ty 8} {J : List (Ty 8)} {p : LPr} {P : List LPr} {q : Nat → Nat → Bool} {Q : List (Nat → Nat → Bool)} (h : Cnt q x J p.k) (h' : CntP x J P Q) : CntP x J (p :: P) (q :: Q) := ⟨h, h'⟩
/-- certificates for the same types -/
theorem LocC.El_congr {L L' : LocC} (h : L'.E = L.E) (mi : Bool) (e : Nat) : L'.El mi e = L.El mi e := by unfold LocC.El; rw [h]

/-- Every list with a root `x` whose other types belong to the list of a certificate with this root, and which satisfies the conditions of this certificate, has more than `B` crossings. -/
theorem LocC.root_cnt (hG : Geo 8) (hR : Refl 8) {L : LocC} {c0 : Nat} (ho : L.Ok c0) {Q : List (List (List Nat) × Bool)} (hq : Q.length = L.P.length) (hk : L.k = 0) (hs : L.cnT Q = true) (mi : Bool) (x : Ty 8) (J : List (Ty 8))
    (hc : code 8 (rel x) = bif mi then revc 8 c0 else c0) (hl : J.length = L.n) {B : Int}
    (hB : 2 * (L.K * B) + lsum (fun r : LC => (r.g : Int) * (r.a * r.b)) L.G < L.B * L.n) (hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ L.El mi (dist x y)) (hQ : CntP x J L.P (Q.map (cnQ mi))) :
    B < pairs (fun x y => (Ty.co x y : Int)) (x :: J) := by
  have fin : ∀ φ : Ty 8 → Ty 8, (∀ y z, Ty.co (φ y) (φ z) = Ty.co y z) → (∀ i, i < 8 → uncode c0 i = rel (φ x) i) →
      (∀ y, y ∈ J → ∃ c, c ∈ L.E.getD (dist (φ x) (φ y)) [] ∧ (∀ i, i < 8 → uncode c i = rel (φ y) i) ∧ dist (φ x) (φ y) = (bif mi then (8 - dist x y) % 8 else dist x y) ∧ code 8 (rel y) = bif mi then revc 8 c else c) →
      B < pairs (fun x y => (Ty.co x y : Int)) (x :: J) := fun φ hφ hx h => by
    obtain ⟨t, _, h2⟩ := loc_case hG ho φ hφ x J hl hx (fun _ => 0) 0 (Z := (L.P.zip Q).map fun s => (s.1, inA (cnQ mi s.2) x))
      (fun p h' => by obtain ⟨q, h1⟩ := zip_mem hq h'; exact ⟨_, List.mem_map.mpr ⟨_, h1, rfl⟩⟩)
      (fun s h' => by obtain ⟨q, h1, h3⟩ := List.mem_map.mp h'; subst h3; exact cntP_map hQ q h1) fun y hy => by
      obtain ⟨c, h3, h4, h6, h7⟩ := h y hy
      obtain ⟨k, h5⟩ := List.mem_iff_getElem?.mp h3
      refine ⟨L.O.getD (dist (φ x) (φ y)) 0 + k, dist (φ x) (φ y), c, ⟨dist_lt _ _, k, h5, rfl⟩, rfl, h4, by rw [Nat.zero_mul]; exact Int.le_refl _, fun s h' => ?_⟩
      obtain ⟨q, h8, h9⟩ := List.mem_map.mp h'
      subst h9
      show inA (cnQ mi q.2) x y ≤ _
      unfold inA
      cases h10 : cnQ mi q.2 (dist x y) (code 8 (rel y)) with
      | false => exact Int.natCast_nonneg _
      | true =>
        rw [h7] at h10
        have h11 := cnT_sound hs h8 mi h6 (dist_lt _ _) h5 h10
        show (1 : Int) ≤ (dgt L.t q.1.A (L.O.getD (dist (φ x) (φ y)) 0 + k) : Int)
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
    exact fin (fun y => y) (fun _ _ => rfl) (fun i hi => by rw [← hc]; exact uncode_code (rel_lt x) i hi) fun y hy => ⟨_, hJ y hy, fun i hi => uncode_code (rel_lt y) i hi, rfl, rfl⟩
  | true =>
    have hc : code 8 (rel x) = revc 8 c0 := hc
    refine fin rf (co_rf hG hR) (fun i hi => ?_) fun y hy => ?_
    · rw [rel_rf x i hi, ← uncode_code (rel_lt x) (8 - 1 - i) (by omega), hc]
      show _ = uncode (code 8 fun i => uncode c0 (8 - 1 - i)) (8 - 1 - i)
      rw [uncode_code (fun i _ => uncode_lt _ _) _ (by omega), show 8 - 1 - (8 - 1 - i) = i by omega]
    · have h1 : code 8 (rel y) ∈ (L.E.getD ((8 - dist x y) % 8) []).map (revc 8) := hJ y hy
      obtain ⟨c, h2, h3⟩ := List.mem_map.mp h1
      refine ⟨c, by rw [dist_rf]; exact h2, fun i hi => ?_, by rw [dist_rf]; rfl, h3.symm⟩
      rw [rel_rf y i hi, ← uncode_code (rel_lt y) (8 - 1 - i) (by omega), ← h3]
      show _ = uncode (code 8 fun i => uncode c (8 - 1 - i)) (8 - 1 - i)
      rw [uncode_code (fun i _ => uncode_lt _ _) _ (by omega), show 8 - 1 - (8 - 1 - i) = i by omega]
end BookCrossing.Cyclic
