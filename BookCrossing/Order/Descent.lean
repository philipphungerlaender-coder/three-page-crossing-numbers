import BookCrossing.Order.Circle
/-! # Families of polynomials that satisfy the moment conditions

The a-vertex `a` has the mark `a`, and the b-vertex `b` has the mark `X b`. To every chord `a b` belongs a polynomial `w a b` in two variables. -/
namespace BookCrossing.Order

/-- the moment conditions -/
structure ZZ (m n p d X : Nat) (w : Nat → Nat → Int → Int → Int) : Prop where
  poly : ∀ a b, a < m → b < n → Q2 p (d + 1) (w a b)
  z1 : ∀ a, a < m → ∀ f, P1 (d + 2) f → ∀ y v, S n (fun b => f (X * b) * w a b y v) = 0
  z2 : ∀ b, b < n → ∀ f, P1 (p + 1) f → ∀ y v, S m (fun a => f a * w a b y v) = 0

variable {m n p d X : Nat} {w : Nat → Nat → Int → Int → Int}
/-- The sum over all chords, weighted with the signed crossings with a fixed chord, vanishes. -/
theorem ZZ.cycle (h : ZZ m n p d X w) (K : Circ m n) (a' b' : Nat) {F : Int → Int → Int} (h1 : ∀ y, P1 (d + 2) (F y)) (h2 : ∀ v, P1 (p + 1) fun y => F y v) (y v : Int) :
    S m (fun a => S n fun b => K.J a b a' b' * (w a b y v * F a (X * b))) = 0 := by
  have e : ∀ a b, K.J a b a' b' * (w a b y v * F a (X * b)) = (tt (K.pa a) (K.pa a') - tt (K.pa a) (K.pb b')) * (F a (X * b) * w a b y v)
      + (tt (K.pb b) (K.pb b') - tt (K.pb b) (K.pa a')) * (F a (X * b) * w a b y v) := fun a b => by unfold Circ.J; grind
  simp only [e, S_add]
  rw [S_eq_zero (n := m) (F := fun a => S n fun b => (tt (K.pa a) (K.pa a') - tt (K.pa a) (K.pb b')) * (F a (X * b) * w a b y v)) fun a ha => by rw [S_mul, h.z1 a ha _ (h1 a)]; simp]
  rw [S_comm, S_eq_zero fun b hb => by rw [S_mul, h.z2 b hb _ (h2 _)]; simp]; rfl

/-- the vectors of polynomials at one a-vertex -/
theorem ZZ.fam (h : ZZ m n p d X w) {a : Nat} (ha : a < m) : Fam n d X fun b v => w a b a v :=
  ⟨fun b hb => (h.poly a b ha hb).right a, fun f hf v => h.z1 a ha f hf a v⟩

/-- `w a b` vanishes at the mark of `a`. -/
theorem ZZ.vertex (h : ZZ m n (p + 1) d X w) (K : Circ m n) (hX : d + 1 ≤ X)
    (hc : ∀ a b a' b', a < m → b < n → a' < m → b' < n → a ≠ a' → b ≠ b' → K.J a b a' b' ≠ 0 → w a b a' (X * b') * w a' b' a (X * b) = 0)
    {a' : Nat} (ha' : a' < m) : ∀ b, b < n → ∀ v, w a' b a' v = 0 := by
  have hF := h.fam ha'
  apply positive hF hX
  -- the sum for a fixed chord `a' b'`
  have h1 : ∀ b', b' < n → S n (fun b => K.J a' b a' b' * (w a' b a' (X * b') * (((X : Int) * b - X * b') * w a' b' a' (X * b)))) = 0 := by
    intro b' hb'
    have h2 := h.cycle K a' b' (F := fun y v => (v - X * b') * w a' b' y v) (fun y => ((h.poly a' b' ha' hb').right y).lin _)
      (fun v => ((h.poly a' b' ha' hb').left v).succ.smul (v - X * b')) a' (X * b')
    rw [S_single_eq ha' fun a ha hne => ?_] at h2
    · exact h2
    · apply S_eq_zero; intro b hb
      by_cases e : b = b'
      · subst e; simp
      · by_cases e1 : K.J a b a' b' = 0
        · rw [e1]; simp
        · have := hc a b a' b' ha hb ha' hb' hne e e1
          grind
  have h3 : S n (fun b' => S n fun b => K.J a' b a' b' * (w a' b a' (X * b') * (((X : Int) * b - X * b') * w a' b' a' (X * b)))) = 0 := S_eq_zero h1
  have e : ∀ b' b, K.J a' b a' b' * (w a' b a' (X * b') * (((X : Int) * b - X * b') * w a' b' a' (X * b)))
      = term X (fun b v => w a' b a' v) b b' + tt (K.pa a') (K.pb b) * (((X * b - X * b') * w a' b a' (X * b')) * w a' b' a' (X * b))
        - tt (K.pa a') (K.pb b') * (((X * b - X * b') * w a' b' a' (X * b)) * w a' b a' (X * b')) := fun b' b => by
    unfold Circ.J term
    rw [K.tt_pb, tt_self, tt_symm (K.pa a') (K.pb b)]
    grind
  simp only [e, S_sub, S_add] at h3
  rw [S_comm (fun b' b => tt (K.pa a') (K.pb b) * (((X * b - X * b') * w a' b a' (X * b')) * w a' b' a' (X * b))),
    S_eq_zero (n := n) (F := fun b => S n fun b' => tt (K.pa a') (K.pb b) * (((X * b - X * b') * w a' b a' (X * b')) * w a' b' a' (X * b))) fun b hb => by
      rw [S_mul, hF.mom (fun u => (X * b - u) * w a' b a' u) ((hF.poly b hb).lin' _) (X * b)]; simp,
    S_eq_zero (n := n) (F := fun b' => S n fun b => tt (K.pa a') (K.pb b') * (((X * b - X * b') * w a' b' a' (X * b)) * w a' b a' (X * b'))) fun b' hb' => by
      rw [S_mul, hF.mom (fun u => (u - X * b') * w a' b' a' u) ((hF.poly b' hb').lin _) (X * b')]; simp,
    S_comm] at h3
  simpa using h3

/-- a product of `p` different linear factors, with the zeros `0, …, p - 1` -/
def falling : Nat → Int → Int
  | 0, _ => 1
  | p + 1, u => (u - p) * falling p u
theorem falling_poly : ∀ p, P1 (p + 1) (falling p)
  | 0 => P1.const 1 0
  | p + 1 => (falling_poly p).lin p
theorem falling_zero : ∀ {p i : Nat}, i < p → falling p i = 0
  | p + 1, i, h => by
    rw [falling]
    by_cases e : i = p
    · subst e; simp
    · rw [falling_zero (by omega)]; simp
theorem falling_ne : ∀ {p i : Nat}, p ≤ i → falling p i ≠ 0
  | 0, _, _ => by simp [falling]
  | p + 1, i, h => by
    rw [falling]
    exact fun h1 => (Int.mul_eq_zero.1 h1).elim (by omega) (falling_ne (by omega))

/-- division by the linear factors of the a-vertices -/
theorem ZZ.div (h : ZZ m n (p + 1) d X w) {w' : Nat → Nat → Int → Int → Int} (hw : ∀ a b, a < m → b < n → Q2 p (d + 1) (w' a b) ∧ ∀ y v, w a b y v = (y - a) * w' a b y v) :
    ZZ m n p d X w' := by
  refine ⟨fun a b ha hb => (hw a b ha hb).1, fun a ha f hf y v => ?_, fun b hb f hf y v => ?_⟩
  · have h1 : P1 p fun y => S n fun b => f (X * b) * w' a b y v := P1.sum fun b hb => ((hw a b ha hb).1.left v).smul _
    refine h1.zeros (fun i => a + 1 + i) (fun i j _ _ e => by omega) (fun i _ => ?_) y
    have h2 := h.z1 a ha f hf (a + 1 + i) v
    rw [S_congr (G := fun b => (1 + i : Int) * (f (X * b) * w' a b (a + 1 + i) v)) fun b hb => by rw [(hw a b ha hb).2]; grind, S_mul] at h2
    exact (Int.mul_eq_zero.1 h2).resolve_left (by omega)
  · -- for a polynomial `F`, the sum is `F y` times the sum for `F = 1`
    have h1 : ∀ F, P1 (p + 1) F → ∀ y, S m (fun a => F a * w' a b y v) = F y * S m fun a => w' a b y v := by
      intro F hF y
      obtain ⟨g, hg, e⟩ := hF.div y
      have h2 := h.z2 b hb g (hg.mono (by omega)) y v
      rw [S_congr (G := fun a => F y * w' a b y v - F a * w' a b y v) fun a ha => by rw [(hw a b ha hb).2]; have := e a; grind, S_sub, S_mul] at h2
      omega
    have h3 : P1 p fun y => S m fun a => w' a b y v := P1.sum fun a ha => (hw a b ha hb).1.left v
    have h4 : P1 p fun y => S m fun a => falling p a * w' a b y v := P1.sum fun a ha => ((hw a b ha hb).1.left v).smul _
    have h5 : ∀ y, S m (fun a => falling p a * w' a b y v) = 0 := h4.zeros (fun i => i) (fun i j _ _ e => by omega) fun i hi => by
      rw [h1 _ (falling_poly p), falling_zero hi]; simp
    have h6 : ∀ y, S m (fun a => w' a b y v) = 0 := h3.zeros (fun i => (p + i : Nat)) (fun i j _ _ e => by omega) fun i hi => by
      have h7 := h5 (p + i : Nat)
      rw [h1 _ (falling_poly p)] at h7
      exact (Int.mul_eq_zero.1 h7).resolve_left (falling_ne (by omega))
    rw [h1 f hf, h6]; simp

/-- If at every crossing one of the two polynomials vanishes, then all polynomials vanish. -/
theorem descent (K : Circ m n) (hX : d + 1 ≤ X) : ∀ (p : Nat) (w : Nat → Nat → Int → Int → Int), ZZ m n p d X w →
    (∀ a b a' b', a < m → b < n → a' < m → b' < n → a ≠ a' → b ≠ b' → K.J a b a' b' ≠ 0 → w a b a' (X * b') * w a' b' a (X * b) = 0) →
    ∀ a b, a < m → b < n → ∀ y v, w a b y v = 0
  | 0, _, h, _, a, b, ha, hb, y, v => h.poly a b ha hb y v
  | p + 1, w, h, hc, a, b, ha, hb, y, v => by
    have h1 : ∀ a b, ∃ G : Int → Int → Int, a < m → b < n → Q2 p (d + 1) G ∧ ∀ y v, w a b y v = (y - a) * G y v := by
      intro a b
      by_cases e : a < m ∧ b < n
      · obtain ⟨G, hG, h2⟩ := (h.poly a b e.1 e.2).div a
        exact ⟨G, fun _ _ => ⟨hG, fun y v => by rw [← h2, h.vertex K hX hc e.1 b e.2]; omega⟩⟩
      · exact ⟨fun _ _ => 0, fun h1 h2 => absurd ⟨h1, h2⟩ e⟩
    have h2 : ∃ w' : Nat → Nat → Int → Int → Int, ∀ a b, a < m → b < n → Q2 p (d + 1) (w' a b) ∧ ∀ y v, w a b y v = (y - a) * w' a b y v :=
      ⟨fun a b => Classical.choose (h1 a b), fun a b => Classical.choose_spec (h1 a b)⟩
    obtain ⟨w', hw⟩ := h2
    rw [(hw a b ha hb).2, descent K hX p w' (h.div hw) (fun a b a' b' ha hb ha' hb' ne ne' hJ => ?_) a b ha hb]
    · simp
    · have h3 := hc a b a' b' ha hb ha' hb' ne ne' hJ
      rw [(hw a b ha hb).2, (hw a' b' ha' hb').2] at h3
      have h4 : ((a' : Int) - a) * ((a : Int) - a') * (w' a b a' (X * b') * w' a' b' a (X * b)) = 0 := by rw [← h3]; grind
      refine (Int.mul_eq_zero.1 h4).resolve_left fun h5 => ?_
      exact (Int.mul_eq_zero.1 h5).elim (by omega) (by omega)
end BookCrossing.Order
