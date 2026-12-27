import BookCrossing.Square.NoSwap
/-!
# Best drawings for large `b` up to `2 a²`

`Close.drw`: a drawing that is close to the construction and better than the formula has the properties `Drw` and `Thin`.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag BookCrossing.Ratio

/-- `10 ^ 24` -/
local notation "𝓔" => (1000000000000000000000000 : Int)

/-! ## Numbers -/
/-- the coarse bound for the error, times `a` -/
theorem coarse_num {a b M κ : Int} (ha : 𝓔 ≤ a) (hab : a ≤ b) (k1 : κ * a ≤ a + b + a) (k0 : 0 ≤ κ) (hM : M = 2 * (3 * (2 * (5 * κ) + 1) * (3 * (2 * (5 * 2) + 1)))) :
    a * (90 * ((a + b) * M) + 86544 * (M * M) + 10368) ≤ 4000000 * (b * b) := by
  have m1 : M = 3780 * κ + 378 := by rw [hM]; grind
  have M0 : 0 ≤ M := by omega
  have m2 : a * M ≤ 20000 * b := by
    have e : a * (3780 * κ + 378) = 3780 * (κ * a) + 378 * a := by grind
    rw [m1, e]; omega
  have m3 : 𝓔 * M ≤ 20000 * b := Int.le_trans (Int.mul_le_mul_of_nonneg_right ha M0) m2
  have b0 : 0 ≤ b := by omega
  have p1 := Int.mul_le_mul_of_nonneg_left m2 (by omega : 0 ≤ a + b)
  have p2 := Int.mul_le_mul_of_nonneg_left m2 M0
  have p3 := Int.mul_le_mul_of_nonneg_left m3 b0
  have p4 := Int.mul_le_mul_of_nonneg_right hab b0
  have p5 := Int.mul_le_mul_of_nonneg_right (by omega : 𝓔 ≤ b) b0
  have e1 : (a + b) * (a * M) = a * ((a + b) * M) := Int.mul_left_comm _ _ _
  have e2 : (a + b) * (20000 * b) = 20000 * (a * b) + 20000 * (b * b) := by grind
  have e3 : M * (a * M) = a * (M * M) := Int.mul_left_comm _ _ _
  have e4 : M * (20000 * b) = 20000 * (b * M) := by grind
  have e5 : b * (𝓔 * M) = 𝓔 * (b * M) := Int.mul_left_comm _ _ _
  have e6 : b * (20000 * b) = 20000 * (b * b) := Int.mul_left_comm _ _ _
  have e7 : a * (90 * ((a + b) * M) + 86544 * (M * M) + 10368) = 90 * (a * ((a + b) * M)) + 86544 * (a * (M * M)) + 10368 * a := by grind
  rw [e1, e2] at p1
  rw [e3, e4] at p2
  rw [e5, e6] at p3
  rw [e7]
  omega
/-- from squares to numbers -/
theorem root_num {a b z K : Int} (h : a * (z * z) ≤ 4000000 * (b * b)) (hK : 4000000 * (K * K) ≤ a) (b0 : 1 ≤ b) : K * z ≤ b := by
  refine Int.not_lt.1 fun g => ?_
  have k1 := Int.mul_le_mul (by omega : b + 1 ≤ K * z) (by omega : b + 1 ≤ K * z) (by omega) (by omega)
  have k2 := Int.mul_le_mul_of_nonneg_right hK (mul_self_nonneg z)
  have e1 : (b + 1) * (b + 1) = b * b + 2 * b + 1 := by grind
  have e2 : 4000000 * (K * K) * (z * z) = 4000000 * (K * z * (K * z)) := by grind
  rw [e1] at k1
  rw [e2] at k2
  omega
/-- an integer near the root -/
theorem exists_root (r : Nat) : ∃ s : Nat, s * s ≤ r ∧ r < (s + 1) * (s + 1) := by
  induction r with
  | zero => exact ⟨0, by decide, by decide⟩
  | succ r ih =>
    obtain ⟨s, h1, h2⟩ := ih
    rcases (by omega : r + 1 < (s + 1) * (s + 1) ∨ r + 1 = (s + 1) * (s + 1)) with g | g
    · exact ⟨s, by omega, g⟩
    · refine ⟨s + 1, by omega, ?_⟩
      have e : (s + 1 + 1) * (s + 1 + 1) = (s + 1) * (s + 1) + 2 * s + 3 := by grind
      omega
theorem exists_root_int {R : Int} (hR : 1 ≤ R) : ∃ S : Int, 1 ≤ S ∧ R ≤ S * S ∧ S * S ≤ 4 * R := by
  obtain ⟨s, h1, h2⟩ := exists_root R.toNat
  have e : ((R.toNat : Nat) : Int) = R := Int.toNat_of_nonneg (by omega)
  have h1' := Int.ofNat_le.2 h1
  have h2' := Int.ofNat_lt.2 h2
  rw [Int.natCast_mul] at h1' h2'
  have s1 : 1 ≤ s := by
    rcases (by omega : s = 0 ∨ 1 ≤ s) with g | g
    · rw [g] at h2; omega
    · exact g
  refine ⟨((s + 1 : Nat) : Int), by omega, by omega, ?_⟩
  have k := Int.mul_le_mul (by omega : ((s + 1 : Nat) : Int) ≤ 2 * s) (by omega : ((s + 1 : Nat) : Int) ≤ 2 * s) (by omega) (by omega)
  have e2 : 2 * (s : Int) * (2 * s) = 4 * (s * s) := by grind
  omega
/-- the number `R` of wrong edges, times its root, is small -/
theorem root_small {a b R S Q : Int} (a0 : 1 ≤ a) (b0 : 1 ≤ b) (hR : 1 ≤ R) (_ : 1 ≤ S) (h1 : a * R ≤ 5001 * b) (h2 : S * S ≤ 4 * R) (h5 : b ≤ 3 * (a * a)) (_ : 0 ≤ Q) (ha : 10000000000000 * (Q * Q) ≤ a) : Q * (R * S) ≤ b := by
  refine Int.not_lt.1 fun g => ?_
  have k1 := Int.mul_le_mul (by omega : b + 1 ≤ Q * (R * S)) (by omega : b + 1 ≤ Q * (R * S)) (by omega) (by omega)
  have e1 : (b + 1) * (b + 1) = b * b + 2 * b + 1 := by grind
  have QQ := mul_self_nonneg Q
  have RR := mul_self_nonneg R
  have bb := mul_self_nonneg b
  have aa := mul_self_nonneg a
  have aR := Int.mul_nonneg (by omega : 0 ≤ a) (by omega : 0 ≤ R)
  -- `(Q R S)² ≤ 4 Q² R³`
  have k2 := Int.mul_le_mul_of_nonneg_left h2 (Int.mul_nonneg QQ RR)
  have e2 : Q * Q * (R * R) * (S * S) = Q * (R * S) * (Q * (R * S)) := by grind
  rw [e2] at k2
  have k3 : b * b + 1 ≤ Q * Q * (R * R) * (4 * R) := by omega
  -- times `a³`
  have a3 : 0 ≤ a * (a * a) := Int.mul_nonneg (by omega) aa
  have k4 := Int.mul_le_mul_of_nonneg_left k3 a3
  have m1 := Int.mul_le_mul h1 h1 aR (by omega)
  have m2 := Int.mul_le_mul m1 h1 aR (Int.mul_nonneg (by omega) (by omega))
  have k5 := Int.mul_le_mul_of_nonneg_left m2 (by omega : 0 ≤ 4 * (Q * Q))
  have e3 : 4 * (Q * Q) * (a * R * (a * R) * (a * R)) = a * (a * a) * (Q * Q * (R * R) * (4 * R)) := by grind
  have e4 : 4 * (Q * Q) * (5001 * b * (5001 * b) * (5001 * b)) = 500300060004 * (Q * Q * (b * (b * b))) := by grind
  rw [e3, e4] at k5
  have b3 : 0 ≤ b * (b * b) := Int.mul_nonneg (by omega) bb
  have k6 := Int.mul_le_mul_of_nonneg_right ha b3
  have k7 := Int.mul_le_mul_of_nonneg_left h5 (Int.mul_nonneg (by omega : 0 ≤ a) bb)
  have e5 : 10000000000000 * (Q * Q) * (b * (b * b)) = 10000000000000 * (Q * Q * (b * (b * b))) := Int.mul_assoc _ _ _
  have e6 : a * (b * b) * b = a * (b * (b * b)) := by grind
  have e7 : a * (b * b) * (3 * (a * a)) = 3 * (a * (a * a) * (b * b)) := by grind
  have e8 : a * (a * a) * (b * b + 1) = a * (a * a) * (b * b) + a * (a * a) := by grind
  rw [e5] at k6
  rw [e6, e7] at k7
  rw [e8] at k4
  have s0 := Int.mul_nonneg a3 bb
  have a3' : 1 ≤ a * (a * a) := by
    have := Int.mul_pos (by omega : 0 < a) (Int.mul_pos (by omega : 0 < a) (by omega : 0 < a))
    omega
  omega

section
variable {m n L a b : Nat} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat}
/-- **A drawing that is better than the formula** has the properties `Drw` and `Thin`. -/
theorem Close.drw (h : Close L a b D sb sa) {x : Int} (hx : 1000 ≤ x) (hL : 𝓔 ≤ L) (ha : 10000000000000 * (𝓔 * (x * x) * (𝓔 * (x * x))) ≤ a) (hab : 𝓔 * (x * x) * a ≤ b) (h5 : (b : Int) ≤ 3 * (a * a))
    (hm : m + 2 = 3 * a) (hn : n ≤ 3 * b) (hn2 : 3 * b ≤ n + 2) (B : Btr a b (crossings D) (tri a (3 * a - m) * tri b (3 * b - n))) :
    ∃ R : Int, Drw R L a b D sb sa ∧ Thin x R a b (gb sb) := by
  have B0 := B.zero
  -- the sizes
  have xx := Int.mul_le_mul hx hx (by decide) (by omega : 0 ≤ x)
  obtain ⟨Q, hQ⟩ : ∃ Q : Int, Q = 𝓔 * (x * x) := ⟨_, rfl⟩
  rw [← hQ] at ha hab
  have Q0 : 𝓔 ≤ Q := by omega
  have QQ := Int.mul_le_mul Q0 Q0 (by decide) (by omega : 0 ≤ Q)
  have a1 : 𝓔 ≤ a := by omega
  have a0 : 0 < (a : Int) := by omega
  have Qa := Int.mul_le_mul_of_nonneg_right Q0 (by omega : 0 ≤ (a : Int))
  have ab : 𝓔 * (a : Int) ≤ b := by omega
  have b0 : (a : Int) ≤ b := by omega
  -- the coarse bound
  have q : a + b ≤ ((a + b) / a + 1) * a ∧ ((a + b) / a + 1) * a ≤ a + b + a := by
    have k1 := Nat.div_add_mod (a + b) a
    have k2 := Nat.mod_lt (a + b) (by omega : 0 < a)
    have k3 : ((a + b) / a + 1) * a = a * ((a + b) / a) + a := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    omega
  generalize (a + b) / a + 1 = κ at *
  have e1 : ((κ * a : Nat) : Int) = (κ : Int) * a := Int.natCast_mul _ _
  obtain ⟨W, X, W0, _, X0, iv, res⟩ := h.coarse_sum (by omega) (by omega) hn (δ := 1) (S := a + b) (κ := κ) (κ' := 2) (k := κ + 2) (by decide) (by omega) (by omega) hn2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have num := coarse_num (a := a) (b := b) (M := M1 κ 2) (κ := κ) a1 b0 (by omega) (by omega) rfl
  obtain ⟨E, hE⟩ : ∃ E : Int, E = 90 * (((a : Int) + b) * M1 κ 2) + 86544 * (M1 κ 2 * M1 κ 2) + 10368 := ⟨_, rfl⟩
  rw [← hE] at num
  have res : 18 * (tri a (3 * a - m) * tri b (3 * b - n)) + (a * excess (gb sb) b * (a * excess (gb sb) b) + b * excess (ga sa) a * (b * excess (ga sa) a)) + 9 * W + 72 * X ≤ 72 * crossings D + E := by
    omega
  have res : (a * excess (gb sb) b * (a * excess (gb sb) b) + b * excess (ga sa) a * (b * excess (ga sa) a)) ≤ E := by omega
  clear hE iv
  have u1 := mul_self_nonneg (a * excess (gb sb) b)
  have u2 := mul_self_nonneg (b * excess (ga sa) a)
  have x0 := excess_nonneg (ga sa) a
  have y0 := excess_nonneg (gb sb) b
  have v1 := Int.le_trans (Int.mul_le_mul_of_nonneg_left (by omega : a * excess (gb sb) b * (a * excess (gb sb) b) ≤ E) (by omega : 0 ≤ (a : Int))) num
  have v2 := Int.le_trans (Int.mul_le_mul_of_nonneg_left (by omega : b * excess (ga sa) a * (b * excess (ga sa) a) ≤ E) (by omega : 0 ≤ (a : Int))) num
  have hX : excess (ga sa) a = 0 := by
    have k := root_num (K := 2) v2 (by omega) (by omega)
    rcases (by omega : excess (ga sa) a = 0 ∨ 1 ≤ excess (ga sa) a) with g | g
    · exact g
    · have k1 := Int.mul_le_mul_of_nonneg_left g (Int.natCast_nonneg b)
      omega
  have hY : 1000000 * ((a : Int) * excess (gb sb) b) ≤ b := root_num v1 (by omega) (by omega)
  have hY2 : 8000000 * (x * x) * ((a : Int) * excess (gb sb) b) ≤ b := by
    refine root_num v1 ?_ (by omega)
    have e : 8000000 * (x * x) * (8000000 * (x * x)) = 64000000000000 * (x * x * (x * x)) := by grind
    have e2 : Q * Q = 𝓔 * 𝓔 * (x * x * (x * x)) := by rw [hQ]; grind
    have e3 := mul_self_nonneg (x * x)
    omega
  have hI := h.no_swap hL a1 ab h5 hm hn hn2 hX B
  have cnt := h.wide_count (by omega) (by omega) (by omega) hn hn2 (by omega) (by omega) hX (by omega)
  have M0 : 0 ≤ MM D sb sa := su_nonneg fun _ => su_nonneg fun _ => bi_nonneg _
  have e2 : (a : Int) * (MM D sb sa + 1) = a * MM D sb sa + a := by rw [Int.mul_add, Int.mul_one]
  have aR : (a : Int) * (MM D sb sa + 1) ≤ 5001 * b := by omega
  obtain ⟨S, S1, S2, S3⟩ := exists_root_int (by omega : 1 ≤ MM D sb sa + 1)
  have RS := root_small (Q := Q) (by omega) (by omega) (by omega : 1 ≤ MM D sb sa + 1) S1 aR S3 h5 (by omega) ha
  have rs := Int.mul_nonneg (by omega : 0 ≤ MM D sb sa + 1) (by omega : 0 ≤ S)
  have Qr := Int.mul_le_mul_of_nonneg_right Q0 rs
  have Qr2 := Int.mul_le_mul_of_nonneg_right (by omega : 4000000 * (x * x) ≤ Q) rs
  have Qa2 := Int.mul_le_mul_of_nonneg_right (by omega : 32000000 * (x * x) ≤ Q) (by omega : 0 ≤ (a : Int))
  have dr : Drw (MM D sb sa + 1) L a b D sb sa := ⟨h, ⟨by omega, ⟨S, S1, S2, by omega⟩, a1, ab, hL, h5⟩, hI, hX, hY, by omega, hm, hn, hn2, by omega⟩
  refine ⟨MM D sb sa + 1, dr, ?_, by omega, ⟨S, S1, S2, by omega⟩, excess (gb sb) b + 2, by omega, fun j hj => ?_, ?_, ?_⟩
  · have e3 : 32000000 * (x * x) * (a : Int) = 8 * (4000000 * (x * x) * a) := by grind
    have := Int.mul_nonneg (by omega : 0 ≤ 4000000 * (x * x)) (by omega : 0 ≤ (a : Int))
    omega
  · have := dev_le (gb_lt sb) hn hj
    omega
  · have e3 : 32000000 * (x * x) * (a : Int) = 4 * (8000000 * (x * x) * a) := by grind
    have e4 : 2 * (4000000 * (x * x) * (a * (excess (gb sb) b + 2))) = 8000000 * (x * x) * (a * excess (gb sb) b) + 2 * (8000000 * (x * x) * a) := by grind
    omega
  · obtain ⟨H, H0, _, H2, H3, _⟩ := dr.dev_b
    have := Int.mul_le_mul H3 H3 (by omega) H0
    omega
/-- **The sharp lower bound** for all sizes of the groups -/
theorem Close.lower_sharp (h : Close L a b D sb sa) {x p q : Int} (hx : 1000 ≤ x) (hL : 𝓔 ≤ L) (hL2 : 2 * x ≤ L) (xu : 500 * (q * q) ≤ x) (ha : 10000000000000 * (𝓔 * (x * x) * (𝓔 * (x * x))) ≤ a) (hab : 𝓔 * (x * x) * a ≤ b) (h5 : (b : Int) ≤ 3 * (a * a))
    (hm : m + 2 = 3 * a) (hn : n ≤ 3 * b) (hn2 : 3 * b ≤ n + 2) (p0 : 0 ≤ p) (q0 : 1 ≤ q) (thr0 : 3 * (b : Int) - n ≠ 1 → p < q ∧ 72 * (p * q) < 16 * (q * q) + 9 * (p * p)) (thr1 : 3 * (b : Int) - n = 1 → 9 * p < 4 * q)
    (hb : q * b ≤ 3 * (p * (a * a)) + q) : ∃ k l : Nat, tri a (3 * a - m) * tri b (3 * b - n) ≤ 4 * (crossings D : Int) + 4 * w m n k l := by
  by_cases B : ∃ k l : Nat, tri a (3 * a - m) * tri b (3 * b - n) ≤ 4 * (crossings D : Int) + 4 * w m n k l
  · exact B
  have B0 : Btr a b (crossings D) (tri a (3 * a - m) * tri b (3 * b - n)) := .of_w hm hn hn2 fun k l => Int.not_le.1 fun g => B ⟨k, l, g⟩
  obtain ⟨R, z, T⟩ := h.drw hx hL ha hab h5 hm hn hn2 B0
  have oa := ord_a (D := D) h.ra
  have hax : 100 * x ≤ a := by
    have xx := Int.mul_le_mul_of_nonneg_right hx (by omega : 0 ≤ x)
    have xx2 := Int.mul_le_mul hx hx (by decide) (by omega : 0 ≤ x)
    have QQ := Int.mul_le_mul_of_nonneg_right (by omega : 1 ≤ 𝓔 * (x * x)) (by omega : 0 ≤ 𝓔 * (x * x))
    omega
  rcases dev_cases h.ga_lt z.hX hm with g | ⟨c, hc, t0, t1, t2⟩
  · exact (z.even g T.t2 B0).elim
  · have e1 : 1 ≤ gs (ga sa) (pl c 1) := by unfold dev at t1; omega
    have e2 : 1 ≤ gs (ga sa) (pl c 2) := by unfold dev at t2; omega
    unfold gs at e1 e2
    obtain ⟨v, hv⟩ := su_exists (P := fun s => Nat.beq (ga sa s) (pl c 2)) e2
    obtain ⟨r, r1, r2⟩ := oa.exists_first v
    obtain ⟨v', hv'⟩ := su_exists (P := fun s => Nat.beq (ga sa s) (pl c 1)) e1
    obtain ⟨s, s1, s2⟩ := oa.rev.exists_first v'
    exact (⟨z, hc, t0, t1, t2, (Int.neg_neg _).symm, (Int.neg_neg _).symm, (Int.neg_neg _).symm, r1.trans (beq_iff.1 hv), r2, s1.trans (beq_iff.1 hv'), s2⟩ :
      Cor R L a b D sb sa c (-dev (gb sb) b c) (-dev (gb sb) b (pl c 1)) (-dev (gb sb) b (pl c 2)) r s).sharp T hx xu hax hL2 p0 q0 thr0 thr1 hb
end
end BookCrossing.Stable
