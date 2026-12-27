import BookCrossing.Wide.Corner
/-!
# Best drawings for large `b`

`Close.drw`: a drawing that is close to the construction and has fewer crossings has the properties `Drw`, for `b ≤ 28 a⁴`.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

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
theorem pow_large (n : Nat) : n ≤ 2 ^ n := Nat.le_of_lt Nat.lt_two_pow_self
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
/-- the logarithm of the number of wrong edges is small as long as `b ≤ 28 a⁴` -/
theorem log_small {a b : Nat} (ha : 150091000000000000000000000000 * 150091000000000000000000000000 ≤ a) (hb : b ≤ 28 * (a * a * (a * a))) (R : Int) (hR : 1 ≤ R) (aR : a * R ≤ 5003 * b) :
    ∃ S : Nat, 1 ≤ S ∧ R ≤ (2 ^ S : Nat) ∧ 𝓔 * (R * S) ≤ b := by
  obtain ⟨s, s1, s2⟩ := exists_root a
  -- `s` is large
  have s3 : 150091000000000000000000000000 ≤ s + 1 := Nat.not_lt.1 fun g => by
    have := Nat.mul_le_mul (Nat.le_of_lt g) (Nat.le_of_lt g); omega
  have a0 : 0 < (a : Int) := by omega
  refine ⟨6 * (s + 1) + 18, by omega, ?_, ?_⟩
  · -- `R` is at most a multiple of `a³`
    obtain ⟨r, rfl⟩ : ∃ r : Nat, R = r := ⟨R.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
    have h1 : a * r ≤ 5003 * b := by
      have e := Int.natCast_mul a r
      omega
    have h2 : a * r ≤ a * (140084 * (a * (a * a))) := by
      have e : a * (140084 * (a * (a * a))) = 5003 * (28 * (a * a * (a * a))) := by grind
      rw [e]; omega
    have h3 := Nat.le_of_mul_le_mul_left h2 (by omega)
    have h4 : a ≤ 2 ^ (2 * (s + 1)) := by
      have e : 2 ^ (2 * (s + 1)) = 2 ^ (s + 1) * 2 ^ (s + 1) := by rw [← Nat.pow_add]; congr 1; omega
      have := Nat.mul_le_mul (pow_large (s + 1)) (pow_large (s + 1))
      omega
    have h5 := Nat.mul_le_mul h4 (Nat.mul_le_mul h4 h4)
    have e : 2 ^ (6 * (s + 1) + 18) = 262144 * (2 ^ (2 * (s + 1)) * (2 ^ (2 * (s + 1)) * 2 ^ (2 * (s + 1)))) := by
      rw [← Nat.pow_add, ← Nat.pow_add, show (262144 : Nat) = 2 ^ 18 from rfl, ← Nat.pow_add]; congr 1; omega
    rw [e]
    exact Int.ofNat_le.2 (by omega)
  · refine Int.le_of_mul_le_mul_left (a := (a : Int)) ?_ a0
    have h1 := Int.mul_le_mul_of_nonneg_right aR (by omega : (0 : Int) ≤ 𝓔 * ((6 * (s + 1) + 18 : Nat) : Int))
    have h2 : 5003 * (𝓔 * ((6 * (s + 1) + 18 : Nat) : Int)) ≤ a := by
      have h3 := Nat.mul_le_mul_right s (by omega : 150090000000000000000000000000 ≤ s)
      omega
    have h3 := Int.mul_le_mul_of_nonneg_left h2 (Int.natCast_nonneg b)
    have e1 : (a : Int) * R * (𝓔 * ((6 * (s + 1) + 18 : Nat) : Int)) = a * (𝓔 * (R * ((6 * (s + 1) + 18 : Nat) : Int))) := by grind
    have e2 : 5003 * (b : Int) * (𝓔 * ((6 * (s + 1) + 18 : Nat) : Int)) = b * (5003 * (𝓔 * ((6 * (s + 1) + 18 : Nat) : Int))) := by grind
    have e3 : (b : Int) * a = a * b := Int.mul_comm _ _
    omega

section
variable {m n L a b : Nat} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat}
/-- **A drawing with fewer crossings than the construction** has the properties `Drw`. -/
theorem Close.drw (h : Close L a b D sb sa) (hL : 𝓔 ≤ L) (ha : 150091000000000000000000000000 * 150091000000000000000000000000 ≤ a) (ab : 𝓔 * (a : Int) ≤ b) (hb : b ≤ 28 * (a * a * (a * a)))
    (hm : m + 2 = 3 * a) (hn : n ≤ 3 * b) (hn2 : 3 * b ≤ n + 2) (B0 : 4 * (crossings D : Int) < tri a (3 * a - m) * tri b (3 * b - n)) :
    ∃ R : Int, Drw R L a b D sb sa ∧ a * R ≤ 5003 * b ∧ ∀ K : Int, 4000000 * (K * K) ≤ a → K * ((a : Int) * excess (gb sb) b) ≤ b := by
  have a0 : 0 < (a : Int) := by omega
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
  have num := coarse_num (a := a) (b := b) (M := M1 κ 2) (κ := κ) (by omega) b0 (by omega) (by omega) rfl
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
  have hD : ∀ j, j < 3 → 0 ≤ b + 100000 * ((a : Int) * (dev (gb sb) b j + 1)) := fun j hj => by
    have := dev_le (gb_lt sb) hn hj
    have k := Int.mul_le_mul_of_nonneg_left (by omega : -(excess (gb sb) b + 1) ≤ dev (gb sb) b j + 1) (by omega : 0 ≤ (a : Int))
    have e : (a : Int) * -(excess (gb sb) b + 1) = -(a * excess (gb sb) b) - a := by grind
    omega
  -- the number of wrong edges between opposite groups
  have cnt := h.wide_count (by omega) (by omega) (by omega) hn hn2 (by omega) (by omega) hX (by omega)
  have M0 : 0 ≤ MM D sb sa := su_nonneg fun _ => su_nonneg fun _ => bi_nonneg _
  have d1 := Nat.div_add_mod b a
  have d2 := Nat.mod_lt b (by omega : 0 < a)
  have d3 : ((a * (b / a) : Nat) : Int) = (a : Int) * ((b / a : Nat) : Int) := Int.natCast_mul _ _
  generalize b / a = t at d1 d3
  have e2 : (a : Int) * (MM D sb sa + t + 1) = a * MM D sb sa + a * t + a := by rw [Int.mul_add, Int.mul_add, Int.mul_one]
  have aM := Int.mul_nonneg (by omega : 0 ≤ (a : Int)) M0
  have aR : (a : Int) * (MM D sb sa + t + 1) ≤ 5003 * b := by omega
  refine ⟨MM D sb sa + t + 1, ⟨h, ⟨by omega, log_small ha hb _ (by omega) aR, by omega, hL, by omega⟩, hX, hY, hD, by omega, hm, hn, hn2, by omega⟩, aR, fun K hK => root_num v1 hK (by omega)⟩
/-- the first vertex of `A_{c+2}` and the last vertex of `A_{c+1}` -/
theorem Drw.cor {R : Int} (z : Drw R L a b D sb sa) {c : Nat} (hc : c < 3) (t0 : dev (ga sa) a c = -2) (t1 : dev (ga sa) a (pl c 1) = 0) (t2 : dev (ga sa) a (pl c 2) = 0) :
    ∃ p s : Fin m, Cor R L a b D sb sa c (-dev (gb sb) b c) (-dev (gb sb) b (pl c 1)) (-dev (gb sb) b (pl c 2)) p s := by
  have oa := ord_a (D := D) z.near.ra
  have := z.reg.r2
  have e1 : 1 ≤ gs (ga sa) (pl c 1) := by unfold dev at t1; omega
  have e2 : 1 ≤ gs (ga sa) (pl c 2) := by unfold dev at t2; omega
  unfold gs at e1 e2
  obtain ⟨v, hv⟩ := su_exists (P := fun s => Nat.beq (ga sa s) (pl c 2)) e2
  obtain ⟨r, r1, r2⟩ := oa.exists_first v
  obtain ⟨v', hv'⟩ := su_exists (P := fun s => Nat.beq (ga sa s) (pl c 1)) e1
  obtain ⟨s, s1, s2⟩ := oa.rev.exists_first v'
  exact ⟨r, s, z, hc, t0, t1, t2, (Int.neg_neg _).symm, (Int.neg_neg _).symm, (Int.neg_neg _).symm, r1.trans (beq_iff.1 hv), r2, s1.trans (beq_iff.1 hv'), s2⟩
end
end BookCrossing.Stable
