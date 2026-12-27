import BookCrossing.Order.Radical
/-! # From the potentials to the moment conditions -/
namespace BookCrossing.Order

/-- polynomials `U i` of degree less than `D` at `N > D` points -/
theorem moments {N D : Nat} (hD : D < N) {μ : Nat → Int} (hμ : ∀ i j, i < N → j < N → μ i = μ j → i = j) {U : Nat → Int → Int} (hU : ∀ i, i < N → P1 D (U i))
    (H : ∀ h, P1 D h → ∀ j, j < N → S N (fun i => (μ j - μ i) * (h (μ i) * U i (μ j))) = 0) (f : Int → Int) (hf : P1 (D + 1) f) (v : Int) :
    S N (fun i => f (μ i) * U i v) = 0 := by
  -- at the points, the sum is `F` times the sum for `F = 1`
  have h1 : ∀ F, P1 (D + 1) F → ∀ j, j < N → S N (fun i => F (μ i) * U i (μ j)) = F (μ j) * S N fun i => U i (μ j) := by
    intro F hF j hj
    obtain ⟨g, hg, e⟩ := hF.div (μ j)
    have h2 := H g hg j hj
    rw [S_ext (G := fun i => F (μ j) * U i (μ j) - F (μ i) * U i (μ j)) fun i => by have := e (μ i); grind, S_sub, S_mul] at h2
    omega
  have h2 : ∀ F : Int → Int, P1 D fun v => S N fun i => F (μ i) * U i v := fun F => P1.sum fun i hi => (hU i hi).smul _
  have hl : ∀ k : Nat, k % N < N := fun k => Nat.mod_lt _ (by omega)
  have h3 : ∀ j, j < N → S N (fun i => U i (μ j)) = 0 := by
    intro j hj
    have hF := lp_poly (fun i => μ ((j + 1 + i) % N)) D
    have h4 : ∀ v, S N (fun i => lp (fun i => μ ((j + 1 + i) % N)) D (μ i) * U i v) = 0 :=
      (h2 _).zeros (fun i => μ ((j + 1 + i) % N)) (fun i i' hi hi' e => mod_inj (hμ _ _ (hl _) (hl _) e) (by omega) (by omega)) fun i hi => by
        rw [h1 _ hF _ (hl _), lp_zero (z := fun i => μ ((j + 1 + i) % N)) hi]; simp
    have h5 := h4 (μ j)
    rw [h1 _ hF j hj] at h5
    refine (Int.mul_eq_zero.1 h5).resolve_left (lp_ne fun i hi e => ?_)
    have h6 := hμ _ _ hj (hl _) e
    have h7 : (j + 0) % N = (j + (1 + i)) % N := by rw [Nat.add_zero, Nat.mod_eq_of_lt hj, ← Nat.add_assoc]; exact h6
    have := mod_inj h7 (by omega) (by omega)
    omega
  exact (h2 f).zeros (fun i => μ i) (fun i j hi hj e => hμ i j (by omega) (by omega) e) (fun i hi => by rw [h1 f hf i (by omega), h3 i (by omega)]; simp) v

variable {m n p d X : Nat} {u : Nat → Nat → Int → Int → Int} {K : Circ m n}
/-- the conditions for all arcs between two vertices of different kinds -/
def AllArcs (K : Circ m n) (p d X : Nat) (u : Nat → Nat → Int → Int → Int) : Prop :=
  ∀ s r, s < r → K.c (r + 1) + K.c (s + 1) = K.c r + K.c s + 1 → K.c r - K.c (s + 1) < p → K.d r - K.d (s + 1) < d + 1 → ArcCond K p d X u s r
theorem good_all (hF : Fpoly m n p d u) (hu : Rad K p d X u) (hp : p < m) (hn : d + 1 < n) (hX : 1 ≤ X) (hA : AllArcs K p d X u) (t : Nat) {h : Int → Int → Int} (hh : Q2 p (d + 1) h) :
    Good K X u t h := by
  intro a b ha hb
  have h1 : p + d + 1 + 1 ≤ t + (m + n) * (p + d + 2) := by
    have := Nat.mul_le_mul_right (p + d + 2) (show 1 ≤ m + n by omega); omega
  have h2 := good_arc hF hu hp hn hX (t := t + (m + n) * (p + d + 2)) hA (p + d + 1) (t + (m + n) * (p + d + 2) - 1) (t + (m + n) * (p + d + 2)) (by omega) (by omega) (by omega) (by omega) h hh
    (fun a h3 h4 => by rw [show t + (m + n) * (p + d + 2) - 1 + 1 = t + (m + n) * (p + d + 2) by omega] at h3; omega)
    (fun b h3 h4 => by rw [show t + (m + n) * (p + d + 2) - 1 + 1 = t + (m + n) * (p + d + 2) by omega] at h3; omega) a b ha hb
  rw [K.R_per_mul] at h2
  exact h2
theorem radical (hF : Fpoly m n p d u) (hu : Rad K p d X u) (hp : p < m) (hn : d + 1 < n) (hX : 1 ≤ X) (hA : AllArcs K p d X u) : ZZ m n p d X u := by
  rcases Nat.eq_zero_or_pos p with h0 | h0
  · subst h0
    exact ⟨hF, fun a ha f _ y v => S_eq_zero fun b hb => by rw [show u a b y v = 0 from hF a b ha hb y v]; simp,
      fun b hb f _ y v => S_eq_zero fun a ha => by rw [show u a b y v = 0 from hF a b ha hb y v]; simp⟩
  have hX' : (X : Int) ≠ 0 := by omega
  -- all jumps vanish at the marks
  have jA : ∀ h, Q2 p (d + 1) h → ∀ a a' b', a < m → a' < m → b' < n → dA n X u h a a' (X * b') = 0 := by
    intro h hh a a' b' ha ha' hb'
    have h1 := good_all hF hu hp hn hX hA (K.pa a) hh a' b' ha' hb'
    have h2 := good_all hF hu hp hn hX hA (K.pa a + 1) hh a' b' ha' hb'
    have h3 := K.c_pa a
    rw [K.R_a (by omega), h3.1, Nat.mod_eq_of_lt ha] at h2
    omega
  have jB : ∀ h, Q2 p (d + 1) h → ∀ b a' b', b < n → a' < m → b' < n → dB m X u h b a' (X * b') = 0 := by
    intro h hh b a' b' hb ha' hb'
    have h1 := good_all hF hu hp hn hX hA (K.pb b) hh a' b' ha' hb'
    have h2 := good_all hF hu hp hn hX hA (K.pb b + 1) hh a' b' ha' hb'
    have h3 := K.d_pb b
    rw [K.R_b (by omega), h3.1, Nat.mod_eq_of_lt hb] at h2
    omega
  refine ⟨hF, fun a ha f hf y v => ?_, fun b hb f hf y v => ?_⟩
  · have h1 : P1 p fun y => S n fun b => f (X * b) * u a b y v := P1.sum fun b hb => ((hF a b ha hb).left v).smul _
    refine h1.zeros (fun i => ((a + (1 + i)) % m : Nat)) (fun i j hi hj e => by have := mod_inj (Int.ofNat_inj.1 e) (by omega) (by omega); omega) (fun i hi => ?_) y
    have ha' : (a + (1 + i)) % m < m := Nat.mod_lt _ (by omega)
    have hne : (a + (1 + i)) % m ≠ a := fun e => by
      have := mod_inj (k := a) (i := 0) (j := 1 + i) (m := m) (by rw [e, Nat.add_zero, Nat.mod_eq_of_lt ha]) (by omega) (by omega); omega
    refine moments hn (μ := fun b => X * b) (U := fun b v => u a b ((a + (1 + i)) % m : Nat) v) (fun i j _ _ e => Int.ofNat_inj.1 (Int.eq_of_mul_eq_mul_left hX' e))
      (fun b hb => (hF a b ha hb).right _) (fun g hg b' hb' => ?_) f hf v
    have h2 := jA (fun _ v => g v) ((Q2.prod hg (P1.const 1 (p - 1))).congr (fun y v => by omega) |> fun h => by rwa [Nat.sub_add_cancel h0] at h) a _ b' ha ha' hb'
    unfold dA at h2
    exact (Int.mul_eq_zero.1 h2).resolve_left (by omega)
  · have h1 : P1 (d + 1) fun v => S m fun a => f a * u a b y v := P1.sum fun a ha => ((hF a b ha hb).right y).smul _
    refine h1.zeros (fun i => X * ((b + (1 + i)) % n : Nat)) (fun i j hi hj e => by have := mod_inj (Int.ofNat_inj.1 (Int.eq_of_mul_eq_mul_left hX' e)) (by omega) (by omega); omega) (fun i hi => ?_) v
    have hb' : (b + (1 + i)) % n < n := Nat.mod_lt _ (by omega)
    have hne : (b + (1 + i)) % n ≠ b := fun e => by
      have := mod_inj (k := b) (i := 0) (j := 1 + i) (m := n) (by rw [e, Nat.add_zero, Nat.mod_eq_of_lt hb]) (by omega) (by omega); omega
    refine moments hp (μ := fun a => a) (U := fun a y => u a b y (X * ((b + (1 + i)) % n : Nat))) (fun i j _ _ e => Int.ofNat_inj.1 e)
      (fun a ha => (hF a b ha hb).left _) (fun g hg a' ha' => ?_) f hf y
    have h2 := jB (fun y _ => g y) ((Q2.prod (P1.const 1 d) hg).congr fun y v => by omega) b a' _ hb ha' hb'
    unfold dB at h2
    have h3 := (Int.mul_eq_zero.1 (Int.neg_eq_zero.1 h2)).resolve_left fun h4 => by
      rw [← Int.mul_sub] at h4
      exact (Int.mul_eq_zero.1 h4).elim hX' (by omega)
    exact h3
end BookCrossing.Order
