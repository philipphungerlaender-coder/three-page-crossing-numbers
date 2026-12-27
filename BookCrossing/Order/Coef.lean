import BookCrossing.Order.Moments
import BookCrossing.Order.Linear
/-! # Polynomials and their coefficients -/
namespace BookCrossing.Order

theorem P1.powers (c : Nat → Int) : ∀ d, P1 d fun x => S d fun i => c i * x ^ i
  | 0 => fun _ => rfl
  | d + 1 => ⟨c 0, fun x => S d fun i => c (i + 1) * x ^ i, P1.powers (fun i => c (i + 1)) d, fun x => by
      dsimp only
      rw [S_succ', ← S_mul, S_ext (G := fun i => x * (c (i + 1) * x ^ i)) (F := fun i => c (i + 1) * x ^ (i + 1)) fun i => by rw [Int.pow_succ]; grind]; simp⟩
theorem P1.coef : ∀ {d : Nat} {f : Int → Int}, P1 d f → ∃ c : Nat → Int, ∀ x, f x = S d fun i => c i * x ^ i
  | 0, _, h => ⟨fun _ => 0, h⟩
  | d + 1, _, ⟨c, g, hg, e⟩ => by
    obtain ⟨c', h'⟩ := hg.coef
    refine ⟨fun i => match i with | 0 => c | i + 1 => c' i, fun x => ?_⟩
    rw [e, h', S_succ', ← S_mul]
    simp only [Int.pow_zero, Int.mul_one, Int.pow_succ]
    congr 1
    exact S_ext (fun i => by grind) d
theorem P1.inj {c : Nat → Int} : ∀ {d : Nat}, (∀ x : Int, S d (fun i => c i * x ^ i) = 0) → ∀ i, i < d → c i = 0
  | d + 1, h, i, hi => by
    have e : ∀ x : Int, c 0 + x * S d (fun i => c (i + 1) * x ^ i) = 0 := fun x => by
      rw [← h x, S_succ', ← S_mul, S_ext (G := fun i => c (i + 1) * x ^ (i + 1)) fun i => by rw [Int.pow_succ]; grind]; simp
    have h0 : c 0 = 0 := by have := e 0; simpa using this
    have h1 : ∀ x : Int, S d (fun i => c (i + 1) * x ^ i) = 0 := (P1.powers (fun i => c (i + 1)) d).zeros (fun i => i + 1) (fun i j _ _ e => by omega) fun i _ => by
      have := e (i + 1)
      rw [h0, Int.zero_add] at this
      exact (Int.mul_eq_zero.1 this).resolve_left (by omega)
    match i, hi with
    | 0, _ => exact h0
    | i + 1, hi => exact P1.inj h1 i (by omega)

/-- the polynomial with the coefficients `c i j`, `i < p`, `j < q` -/
def pv (p q : Nat) (c : Nat → Nat → Int) (y v : Int) : Int := S p fun i => (S q fun j => c i j * v ^ j) * y ^ i
theorem pv_poly (p q : Nat) (c : Nat → Nat → Int) : Q2 p q (pv p q c) := by
  unfold pv
  induction p generalizing c with
  | zero => exact fun _ _ => rfl
  | succ p ih => exact ⟨_, _, P1.powers (c 0) q, ih fun i => c (i + 1), fun y v => by
      dsimp only
      rw [S_succ', ← S_mul, S_ext (G := fun i => (S q fun j => c (i + 1) j * v ^ j) * y ^ (i + 1)) (F := fun i => y * _) fun i => by rw [Int.pow_succ]; grind]; simp⟩
theorem pv_inj {p q : Nat} {c : Nat → Nat → Int} (h : ∀ y v, pv p q c y v = 0) (i j : Nat) (hi : i < p) (hj : j < q) : c i j = 0 :=
  P1.inj (fun v => P1.inj (c := fun i => S q fun j => c i j * v ^ j) (fun y => h y v) i hi) j hj
theorem Q2.coef {q : Nat} : ∀ {p : Nat} {F : Int → Int → Int}, Q2 p q F → ∃ c : Nat → Nat → Int, ∀ y v, F y v = pv p q c y v
  | 0, _, h => ⟨fun _ _ => 0, h⟩
  | p + 1, _, ⟨c, G, hc, hG, e⟩ => by
    obtain ⟨c0, h0⟩ := hc.coef
    obtain ⟨c', h'⟩ := hG.coef
    refine ⟨fun i => match i with | 0 => c0 | i + 1 => c' i, fun y v => ?_⟩
    rw [e, h0, h']
    unfold pv
    rw [S_succ', ← S_mul]
    simp only [Int.pow_zero, Int.mul_one, Int.pow_succ]
    congr 1
    exact S_ext (fun i => by grind) p
theorem pv_add (p q : Nat) (c c' : Nat → Nat → Int) (y v : Int) : pv p q (fun i j => c i j + c' i j) y v = pv p q c y v + pv p q c' y v := by
  unfold pv
  simp only [Int.add_mul, S_add]
theorem pv_smul (p q : Nat) (a : Int) (c : Nat → Nat → Int) (y v : Int) : pv p q (fun i j => a * c i j) y v = a * pv p q c y v := by
  unfold pv
  simp only [Int.mul_assoc, S_mul]
theorem pv_sum (p q : Nat) (a : Nat → Int) (c : Nat → Nat → Nat → Int) (y v : Int) : ∀ n, pv p q (fun i j => S n fun k => a k * c k i j) y v = S n fun k => a k * pv p q (c k) y v
  | 0 => by unfold pv; exact S_eq_zero fun i _ => by rw [S_eq_zero fun j _ => by simp [S]]; simp
  | n + 1 => by
    rw [S_succ, ← pv_sum p q a c y v n, ← pv_smul, ← pv_add]; rfl
theorem pv_zero {p q : Nat} {c : Nat → Nat → Int} (h : ∀ i j, i < p → j < q → c i j = 0) (y v : Int) : pv p q c y v = 0 :=
  S_eq_zero fun i hi => by rw [S_eq_zero fun j hj => by rw [h i j hi hj]; simp]; simp
/-- a polynomial that vanishes on a grid -/
theorem grid {p q : Nat} {F : Int → Int → Int} (hF : Q2 p q F) {α β : Nat → Int} (hα : ∀ i j, i < p → j < p → α i = α j → i = j) (hβ : ∀ i j, i < q → j < q → β i = β j → i = j)
    (h : ∀ i j, i < p → j < q → F (α i) (β j) = 0) (y v : Int) : F y v = 0 :=
  (hF.left v).zeros α hα (fun i hi => (hF.right (α i)).zeros β hβ (fun j hj => h i j hi hj) v) y
theorem Lin.pv {p q : Nat} {c : (Nat → Int) → Nat → Nat → Int} (h : ∀ i j, i < p → j < q → Lin fun z => c z i j) (y v : Int) : Lin fun z => pv p q (c z) y v :=
  Lin.sum fun i hi => (Lin.sum fun j hj => (h i j hi hj).mul_right _).mul_right _
end BookCrossing.Order
