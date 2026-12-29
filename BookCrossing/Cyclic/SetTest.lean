import BookCrossing.Cyclic.SetCert
/-!
A test for the certificates of `SetCert`, for the kernel. As in `LocTest`, the inequalities of one type with all other types of the set are digits of a few large numbers.
-/
namespace BookCrossing.Cyclic
open BookCrossing BookCrossing.Check
open BookCrossing.Num (sumN sumN_congr sumN_comm sumN_mul)

namespace LocC
variable (L : LocC)
/-- The test for the type with the index `i`, the distance `d` and the page function `c`. `M` is the list `ml` and `V` the table of the distance `d`. -/
noncomputable def elS (w : Nat) (M : List (Nat × Nat)) (V : List (List Nat)) (go one top ps ng cp cn k0 h2 i c : Nat) : Bool :=
  force (Nat.mul L.t i) fun j => force (sumR (fun p : Nat × Nat => Nat.mul (dg w j p.1) p.2) M) fun R => force (dg w j L.H) fun h =>
    and (DC.okB top (Nat.sub (Nat.add (Nat.add (Nat.mul L.K (DC.crN c V 0)) go) (Nat.add (Nat.mul (Nat.add (Nat.add (dg w j go) (Nat.sub L.S h)) k0) one) top)) (Nat.add R h2)))
      (Nat.ble (Nat.add (Nat.add (Nat.add (dg w j R) (dg w j ps)) cp) (Nat.mul 2 h)) (Nat.add (Nat.add (dg w j ng) (Nat.mul (Nat.mul 2 L.n) h)) cn))
/-- The test for some ranges of the list: distance, first position and number of types -/
noncomputable def okSR (Pa : List (Nat × Nat × Nat)) : Bool := L.ev fun L => force (Nat.pow 2 L.t) fun w => evLL (tbl L.t L.E) fun J => evN L.ml fun M => evL ((List.range 8).map L.ln) fun l =>
  force L.go fun go => force (oneN L.t L.N) fun one => force (Nat.mul (Nat.pow 2 (Nat.pred L.t)) one) fun top => force L.ps fun ps => force L.ng fun ng => force (Int.toNat L.c1) fun cp => force (Int.toNat (-L.c1)) fun cn =>
    force (Nat.add (Nat.mul 2 L.oh) L.S) fun k0 => force (Nat.add L.H (Nat.mul (Nat.add L.c2 (Nat.mul 2 L.S)) one)) fun h2 =>
      allL (fun q => evLL (vt L.t (fun d => l.getD d 0) J q.1) fun V => allX (fun i c => L.elS w M V go one top ps ng cp cn k0 h2 i c) (((L.E.getD q.1 []).drop q.2.1).take q.2.2) (Nat.add (L.O.getD q.1 0) q.2.1)) Pa
variable {L}
/-- the inequalities for one type -/
theorem elS_sound (hf : L.Fa) {i d c : Nat} (hi : L.At i d c)
    (h : L.elS (2 ^ L.t) L.ml (vt L.t L.ln (tbl L.t L.E) d) L.go (oneN L.t L.N) (Nat.mul (Nat.pow 2 (Nat.pred L.t)) (oneN L.t L.N)) L.ps L.ng (Int.toNat L.c1) (Int.toNat (-L.c1)) (Nat.add (Nat.mul 2 L.oh) L.S)
      (Nat.add L.H (Nat.mul (Nat.add L.c2 (Nat.mul 2 L.S)) (oneN L.t L.N))) i c = true) :
    (∀ e j c', 2 * e ≤ 8 → L.At j ((d + e) % 8) c' → L.frm i j + (L.h i + L.h j) ≤ L.K * (crel 8 e (uncode c) (uncode c') : Int)) ∧
    L.frm i i + L.lin i + L.B ≤ 2 * (((L.n : Int) - 1) * L.h i) := by
  have htp := hf.t0
  have h4 := hf.b1
  have h5 := hf.b2
  have iN := hi.lt hf
  unfold elS at h
  rw [force_eq, force_eq, force_eq, crN_vt, show sumR (fun p : Nat × Nat => Nat.mul (dg (2 ^ L.t) (Nat.mul L.t i) p.1) p.2) L.ml = L.row i from L.ml_row i, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have hH := hf.h
  have e2 : 2 ^ L.t = 2 * 2 ^ (L.t - 1) := by obtain ⟨s, hs⟩ : ∃ s, L.t = s + 1 := ⟨L.t - 1, by omega⟩; rw [hs, Nat.pow_succ, Nat.add_sub_cancel]; omega
  have go := fun {j : Nat} (hj : j < L.N) => go_dgt hf hj
  have one := fun {j : Nat} (hj : j < L.N) => show dgt L.t (oneN L.t L.N) j = 1 by rw [oneN_eq htp]; exact onesN_dgt _ htp _ j hj
  obtain ⟨cr64, crd⟩ := cr_dgt hf (d := d) (c := c)
  have Hi := hH i iN
  have hK := Nat.add_mul L.K 1 64
  -- the inequalities with all other types
  let CR : Nat := crP L.t L.ln L.E d c
  let k1 : Nat := dgt L.t L.go i + (L.S - dgt L.t L.H i) + (2 * L.oh + L.S)
  let k2 : Nat := L.c2 + 2 * L.S
  have key : ∀ j, j < L.N → dgt L.t (L.row i) j + dgt L.t L.H j + k2 ≤ L.K * dgt L.t CR j + dgt L.t L.go j + k1 := by
    have dZ : ∀ j, j < L.N → dgt L.t (L.K * CR + L.go + k1 * oneN L.t L.N) j = L.K * dgt L.t CR j + dgt L.t L.go j + k1 ∧ L.K * dgt L.t CR j + dgt L.t L.go j + k1 < 2 ^ (L.t - 1) := by
      have bd : ∀ j, j < L.N → L.K * dgt L.t CR j + dgt L.t L.go j + k1 < 2 ^ (L.t - 1) := fun j hj => by
        have b1 := Nat.mul_le_mul_left L.K (cr64 j)
        have b1 : L.K * dgt L.t CR j ≤ L.K * 64 := b1
        have b2 := (go hj).2
        have b3 := (go iN).2
        show _ + (dgt L.t L.go i + (L.S - dgt L.t L.H i) + (2 * L.oh + L.S)) < _
        omega
      intro j hj
      refine ⟨?_, bd j hj⟩
      have := dgt_sum L.t L.N (fun p : Nat × Nat => p.1) (fun p => p.2) [(L.K, CR), (1, L.go), (k1, oneN L.t L.N)] (fun j hj => by
        simp only [sumG]; rw [one hj]; have := bd j hj; omega) j hj
      simp only [sumG] at this
      rw [one hj, show L.K * CR + (1 * L.go + (k1 * oneN L.t L.N + 0)) = L.K * CR + L.go + k1 * oneN L.t L.N by omega] at this
      rw [this]; omega
    have dW : ∀ j, j < L.N → dgt L.t (L.row i + L.H + k2 * oneN L.t L.N) j = dgt L.t (L.row i) j + dgt L.t L.H j + k2 ∧ dgt L.t (L.row i) j + dgt L.t L.H j + k2 ≤ 2 ^ (L.t - 1) := by
      have bd : ∀ j, j < L.N → dgt L.t (L.row i) j + dgt L.t L.H j + k2 ≤ 2 ^ (L.t - 1) := fun j hj => by
        have b1 := row_le hf iN hj
        have b2 := hH j hj
        show _ + (L.c2 + 2 * L.S) ≤ _
        omega
      intro j hj
      refine ⟨?_, bd j hj⟩
      have := dgt_sum L.t L.N (fun p : Nat × Nat => p.1) (fun p => p.2) [(1, L.row i), (1, L.H), (k2, oneN L.t L.N)] (fun j hj => by
        simp only [sumG]; rw [one hj]; have := bd j hj; have := Nat.pow_pos (n := L.t - 1) (show 0 < 2 by decide); omega) j hj
      simp only [sumG] at this
      rw [one hj, show 1 * L.row i + (1 * L.H + (k2 * oneN L.t L.N + 0)) = L.row i + L.H + k2 * oneN L.t L.N by omega] at this
      rw [this]; omega
    intro j hj
    have h6 := ok_cmp (Z := L.K * CR + L.go + k1 * oneN L.t L.N) (W := L.row i + L.H + k2 * oneN L.t L.N) htp (by omega) (by
      have e : L.K * CR + L.go + k1 * oneN L.t L.N + 2 ^ (L.t - 1) * oneN L.t L.N - (L.row i + L.H + k2 * oneN L.t L.N) = (L.K * CR + L.go) + (k1 * oneN L.t L.N + 2 ^ (L.t - 1) * oneN L.t L.N) - (L.row i + (L.H + k2 * oneN L.t L.N)) := by rw [Nat.add_assoc, Nat.add_assoc (L.row i)]
      rw [e]; exact h1) (fun j hj => by rw [(dZ j hj).1]; exact (dZ j hj).2) (fun j hj => by rw [(dW j hj).1]; exact (dW j hj).2) hj
    rw [(dZ j hj).1, (dW j hj).1] at h6; exact h6
  constructor
  · intro e j c' he hj
    have hd := hi.1
    have jN := hj.lt hf
    have h6 := key _ jN
    have hj' := hj
    obtain ⟨hd', k, hk, rfl⟩ := hj'
    rw [show dgt L.t CR (L.O.getD ((d + e) % 8) 0 + k) = crel 8 (((d + e) % 8 + 8 - d) % 8) (uncode c) (uncode c') from crd _ k c' hd' hk, show ((d + e) % 8 + 8 - d) % 8 = e by omega, row_eq hf iN jN, (go jN).1] at h6
    generalize L.O.getD ((d + e) % 8) 0 + k = j at *
    have h7 : _ + (L.c2 + 2 * L.S) ≤ _ + (dgt L.t L.go i + (L.S - dgt L.t L.H i) + (2 * L.oh + L.S)) := h6
    rw [(go iN).1] at h7
    have h8 := Int.ofNat_le.mpr h7
    have h9 := dot_shift L.t i j L.G
    have s1 : ((L.S - dgt L.t L.H i : Nat) : Int) = (L.S : Int) - dgt L.t L.H i := Int.ofNat_sub Hi
    have s2 : (L.c2 : Int) = (sumG (fun r : LC => r.g * (r.o * r.o)) L.G : Nat) := by unfold c2; rw [sumR_eq]; rfl
    have s3 := sumG_int (fun p : LPr => dgt L.t p.A i * dgt L.t p.Q j + dgt L.t p.Q i * dgt L.t p.A j) L.P
    rw [lsum_ext (fun p : LPr => by rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul]) L.P] at s3
    simp only [Int.natCast_add, Int.natCast_mul, s1, s2, s3] at h8
    show lsum (fun r : LC => (r.g : Int) * (((dgt L.t r.A i : Int) - r.o) * ((dgt L.t r.A j : Int) - r.o))) L.G + lsum (fun p : LPr => (dgt L.t p.A i : Int) * dgt L.t p.Q j + dgt L.t p.Q i * dgt L.t p.A j) L.P
      + (((dgt L.t L.H i : Int) - L.oh) + ((dgt L.t L.H j : Int) - L.oh)) ≤ _
    omega
  · have h3 := Nat.le_of_ble_eq_true h2
    obtain ⟨m1, m2⟩ := lin_dgt hf iN
    have h3 : dgt L.t (L.row i) i + dgt L.t L.ps i + Int.toNat L.c1 + 2 * dgt L.t L.H i ≤ dgt L.t L.ng i + 2 * L.n * dgt L.t L.H i + Int.toNat (-L.c1) := h3
    rw [row_eq hf iN iN, m1, m2] at h3
    have h3 := Int.ofNat_le.mpr h3
    have l1 := lin_id L.t i L.G
    have l2 : lsum (fun p : LPr => (dgt L.t p.A i : Int) * dgt L.t p.Q i + dgt L.t p.Q i * dgt L.t p.A i) L.P = ((sumG (fun p : LPr => dgt L.t p.A i * dgt L.t p.Q i + dgt L.t p.Q i * dgt L.t p.A i) L.P : Nat) : Int) := by
      rw [sumG_int]; apply lsum_ext; intro p
      rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul]
    have l3 : lsum (fun p : LPr => -(2 * p.k) * (dgt L.t p.Q i : Int)) L.P = -((sumG (fun p : LPr => 2 * p.k * dgt L.t p.Q i) L.P : Nat) : Int) := by
      rw [sumG_int]
      generalize L.P = P
      induction P with
      | nil => rfl
      | cons p P ih => simp only [lsum]; rw [ih, Int.natCast_mul, Int.natCast_mul]; grind
    have l4 : ((Int.toNat L.c1 : Nat) : Int) - (Int.toNat (-L.c1) : Nat) = lsum (fun r : LC => (r.g : Int) * (r.o * r.o) - r.g * ((r.a + r.b) * r.o)) L.G + L.B + 2 * (((L.n : Int) - 1) * L.oh) := by
      show _ = L.c1; omega
    unfold frm lin h
    rw [l2, l3]
    show lsum (fun r : LC => (r.g : Int) * (((dgt L.t r.A i : Int) - r.o) * ((dgt L.t r.A i : Int) - r.o))) L.G + _ + (lsum (fun r : LC => (r.g : Int) * ((r.a + r.b) * ((dgt L.t r.A i : Int) - r.o))) L.G + _) + L.B ≤ 2 * (((L.n : Int) - 1) * ((dgt L.t L.H i : Int) - L.oh))
    simp only [Int.natCast_add, Int.natCast_mul] at h3
    generalize lsum _ L.G = s1 at *
    generalize lsum _ L.G = s2 at *
    generalize lsum _ L.G = s3 at *
    generalize (sumG _ L.G : Int) = s4 at *
    generalize (sumG _ L.G : Int) = s5 at *
    generalize (sumG _ L.G : Int) = s6 at *
    generalize (sumG _ L.P : Int) = s7 at *
    generalize (sumG _ L.P : Int) = s8 at *
    generalize ((Int.toNat L.c1 : Nat) : Int) = s9 at *
    generalize ((Int.toNat (-L.c1) : Nat) : Int) = s10 at *
    grind
/-- the certificate is correct if the tests for all ranges succeed -/
theorem okSR_sound {Pa : List (Nat × Nat × Nat)} (hP : L.P = []) (hF : L.factD = true) (hc : covP L.E Pa = true) (h : ∀ q, q ∈ Pa → ∃ Pb, q ∈ Pb ∧ L.okSR Pb = true) : L.OkS := by
  have hf := fact_parts hF
  have key : ∀ i d c, L.At i d c → (∀ e j c', 2 * e ≤ 8 → L.At j ((d + e) % 8) c' → L.frm i j + (L.h i + L.h j) ≤ L.K * (crel 8 e (uncode c) (uncode c') : Int)) ∧
      L.frm i i + L.lin i + L.B ≤ 2 * (((L.n : Int) - 1) * L.h i) := fun i d c hi => by
    obtain ⟨h1, k, h2, h3⟩ := hi
    obtain ⟨q, q1, q2, q3, q4⟩ := covP_sound hc h1 h2
    obtain ⟨Pb, q5, q6⟩ := h q q1
    unfold okSR at q6
    rw [ev_eq, force_eq, evLL_eq, evN_eq, evL_eq, force_eq, force_eq, force_eq, force_eq, force_eq, force_eq, force_eq, force_eq, force_eq] at q6
    have h4 := allL_sound q6 q q5
    rw [evLL_eq] at h4
    have ev : vt L.t (fun d => ((List.range 8).map L.ln).getD d 0) (tbl L.t L.E) q.1 = vt L.t L.ln (tbl L.t L.E) q.1 := by
      have e8 : ∀ d, d < 8 → ((List.range 8).map L.ln).getD d 0 = L.ln d := fun d hd => by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hd]; rfl
      unfold vt
      apply List.map_congr_left; intro a _
      apply List.map_congr_left; intro p _
      exact catN_len 8 0 fun d hd => e8 d (by omega)
    rw [ev] at h4
    have h5 : (((L.E.getD q.1 []).drop q.2.1).take q.2.2)[k - q.2.1]? = some c := by
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, show q.2.1 + (k - q.2.1) = k by omega, q2]; exact h2
    have h6 := allX_sound h4 (k - q.2.1) c h5
    rw [show Nat.add (L.O.getD q.1 0) q.2.1 + (k - q.2.1) = i by show L.O.getD q.1 0 + q.2.1 + (k - q.2.1) = i; rw [h3, q2]; omega, q2] at h6
    exact elS_sound hf ⟨h1, k, h2, h3⟩ h6
  refine ⟨hP, hf.sh, fun i d c i' d' c' h h' => ?_, fun i d c hi => (key i d c hi).2⟩
  rcases cr_half flip8 ⟨d, c, []⟩ ⟨d', c', []⟩ h.1 h'.1 with ⟨e, h1, h2, h3⟩ | ⟨e, h1, h2, h3⟩
  · rw [h3]
    have h2 : (d + e) % 8 = d' := h2
    subst h2; exact (key i d c h).1 e i' c' h1 h'
  · rw [h3]
    have h2 : (d' + e) % 8 = d := h2
    subst h2
    rw [frm_symm, Int.add_comm (L.h i)]; exact (key i' d' c' h').1 e i c h1 h
noncomputable def okS (L : LocC) : Bool := and L.factD (and (covP L.E (allR L.E)) (L.okSR (allR L.E)))
theorem okS_sound (hP : L.P = []) (h : L.okS = true) : L.OkS := by
  unfold okS at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  exact okSR_sound hP h.1 h.2.1 fun q hq => ⟨_, hq, h.2.2⟩
end LocC
end BookCrossing.Cyclic
