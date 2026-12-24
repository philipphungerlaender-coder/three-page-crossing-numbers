import BookCrossing.Check.Drawing
/-! Lower bound from a certificate without side conditions. -/
namespace BookCrossing.Check
open BookCrossing

/-- `a n² ≤ 2 b c + b s n` for every drawing with `c` crossings, if `lam = a μ` and `M = b μ`; `s` bounds the self-crossing numbers. -/
theorem Cert.plain_lower (C : Cert) (a b μ s : Nat) (hl : C.lam = a * μ) (hM : C.M = b * μ) (hμ : 0 < μ) (hm : 0 < C.m) (hc : C.cap 0 = true)
    (hT : ∀ φ, φ ∈ C.Lt → ∀ q g, φ.lit q g = φ.lit 0 g) (H : ∀ g h, g ≤ h → h < C.m → C.check g h = true) (hs : ∀ g : Fin C.m, selfMax C.m g.val ≤ s)
    (n : Nat) (D : BookDrawing C.m n 3) : a * (n * n) ≤ 2 * b * crossings D + b * s * n := by
  obtain ⟨T, h1, h2⟩ := exists_types hm s (fun x => Nat.le_trans (co_self_le x) (hs x.g)) n D
  have h3 := C.quad_bound (C.all_pairs hc hT H) T
  rw [h1, hl, hM] at h3
  generalize dsum (fun x y : Ty C.m => (Ty.co x y : Int)) T = S at *
  have pos : (0 : Int) < μ := by omega
  have h4 : (μ : Int) * (a * (n * n)) ≤ μ * (b * S) := by
    have e1 : ((a * μ : Nat) : Int) * ((n : Int) * n) = μ * (a * (n * n)) := by rw [Int.natCast_mul]; grind
    have e2 : ((b * μ : Nat) : Int) * S = μ * (b * S) := by rw [Int.natCast_mul]; grind
    rw [e1, e2] at h3; exact h3
  have h5 := Int.le_of_mul_le_mul_left h4 pos
  have h6 : (b : Int) * S ≤ b * (2 * crossings D + s * n) := Int.mul_le_mul_of_nonneg_left h2 (Int.natCast_nonneg b)
  have h7 : ((a * (n * n) : Nat) : Int) ≤ ((2 * b * crossings D + b * s * n : Nat) : Int) := by
    simp only [Int.natCast_mul, Int.natCast_add]
    have e : (b : Int) * (2 * crossings D + s * n) = 2 * b * crossings D + b * s * n := by grind
    rw [e] at h6
    exact Int.le_trans h5 h6
  exact Int.ofNat_le.mp h7
end BookCrossing.Check
