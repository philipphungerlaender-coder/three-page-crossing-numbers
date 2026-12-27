import BookCrossing.Order.Sum
/-! # Polynomials in one and two variables as functions -/
namespace BookCrossing.Order

/-- `f` is a polynomial of degree less than `d` -/
def P1 : Nat → (Int → Int) → Prop
  | 0, f => ∀ x, f x = 0
  | d + 1, f => ∃ c g, P1 d g ∧ ∀ x, f x = c + x * g x
namespace P1
theorem congr {f g : Int → Int} (h : ∀ x, f x = g x) : ∀ {d : Nat}, P1 d f → P1 d g
  | 0, hf => fun x => (h x).symm.trans (hf x)
  | _ + 1, ⟨c, k, hk, e⟩ => ⟨c, k, hk, fun x => (h x).symm.trans (e x)⟩
theorem zero : ∀ d, P1 d fun _ => 0
  | 0 => fun _ => rfl
  | d + 1 => ⟨0, fun _ => 0, zero d, fun x => by simp⟩
theorem of_zero {f : Int → Int} (h : ∀ x, f x = 0) (d : Nat) : P1 d f := (zero d).congr fun x => (h x).symm
theorem const (c : Int) (d : Nat) : P1 (d + 1) fun _ => c := ⟨c, fun _ => 0, zero d, fun x => by simp⟩
theorem succ : ∀ {d : Nat} {f : Int → Int}, P1 d f → P1 (d + 1) f
  | 0, _, h => of_zero h 1
  | _ + 1, _, ⟨c, g, hg, e⟩ => ⟨c, g, hg.succ, e⟩
theorem mono {d : Nat} {f : Int → Int} (h : P1 d f) : ∀ {d' : Nat}, d ≤ d' → P1 d' f
  | 0, hd => by have : d = 0 := by omega
                subst this; exact h
  | d' + 1, hd => by
    by_cases e : d = d' + 1
    · subst e; exact h
    · exact (h.mono (by omega)).succ
theorem add : ∀ {d : Nat} {f g : Int → Int}, P1 d f → P1 d g → P1 d fun x => f x + g x
  | 0, _, _, hf, hg => fun x => by dsimp only; rw [hf x, hg x]; rfl
  | _ + 1, _, _, ⟨c, k, hk, e⟩, ⟨c', k', hk', e'⟩ => ⟨c + c', fun x => k x + k' x, hk.add hk', fun x => by dsimp only; rw [e, e']; grind⟩
theorem smul (a : Int) : ∀ {d : Nat} {f : Int → Int}, P1 d f → P1 d fun x => a * f x
  | 0, _, hf => fun x => by dsimp only; rw [hf x]; simp
  | _ + 1, _, ⟨c, k, hk, e⟩ => ⟨a * c, fun x => a * k x, hk.smul a, fun x => by dsimp only; rw [e]; grind⟩
theorem sub {d : Nat} {f g : Int → Int} (hf : P1 d f) (hg : P1 d g) : P1 d fun x => f x - g x :=
  (hf.add (hg.smul (-1))).congr fun x => by grind
theorem neg {d : Nat} {f : Int → Int} (hf : P1 d f) : P1 d fun x => - f x := (hf.smul (-1)).congr fun x => by grind
theorem mulx {d : Nat} {f : Int → Int} (hf : P1 d f) : P1 (d + 1) fun x => x * f x := ⟨0, f, hf, fun x => by simp⟩
theorem lin {d : Nat} {f : Int → Int} (hf : P1 d f) (r : Int) : P1 (d + 1) fun x => (x - r) * f x :=
  (hf.mulx.add (hf.smul (-r)).succ).congr fun x => by grind
theorem lin' {d : Nat} {f : Int → Int} (hf : P1 d f) (r : Int) : P1 (d + 1) fun x => (r - x) * f x := (hf.lin r).neg.congr fun x => by grind
theorem sum {d : Nat} {F : Nat → Int → Int} : ∀ {n : Nat}, (∀ i, i < n → P1 d (F i)) → P1 d fun x => S n fun i => F i x
  | 0, _ => zero d
  | n + 1, h => (sum fun i hi => h i (by omega)).add (h n (by omega))
theorem shift (r : Int) : ∀ {d : Nat} {f : Int → Int}, P1 d f → P1 d fun x => f (x + r)
  | 0, _, hf => fun x => hf _
  | d + 1, _, ⟨c, k, hk, e⟩ => ((const c d).add ((hk.shift r).lin (-r))).congr fun x => by rw [e]; grind
/-- division by `x - r` -/
theorem div (r : Int) : ∀ {d : Nat} {f : Int → Int}, P1 (d + 1) f → ∃ g, P1 d g ∧ ∀ x, f x - f r = (x - r) * g x
  | 0, _, ⟨c, k, hk, e⟩ => ⟨fun _ => 0, zero 0, fun x => by rw [e, e, hk x, hk r]; simp⟩
  | d + 1, _, ⟨c, k, hk, e⟩ => by
    obtain ⟨g, hg, h⟩ := hk.div r
    refine ⟨fun x => k x + r * g x, hk.add (hg.smul r).succ, fun x => ?_⟩
    rw [e, e]
    have := h x
    grind
/-- a polynomial of degree less than `d` with `d` zeros vanishes -/
theorem zeros : ∀ {d : Nat} {f : Int → Int} (z : Nat → Int), P1 d f → (∀ i j, i < d → j < d → z i = z j → i = j) → (∀ i, i < d → f (z i) = 0) → ∀ x, f x = 0
  | 0, _, _, hf, _, _, x => hf x
  | d + 1, f, z, hf, hz, h0, x => by
    obtain ⟨g, hg, h⟩ := hf.div (z d)
    have h1 := h0 d (by omega)
    have h2 : ∀ x, g x = 0 := hg.zeros z (fun i j hi hj e => hz i j (by omega) (by omega) e) fun i hi => by
      have h3 := h (z i)
      rw [h1, h0 i (by omega)] at h3
      have h4 : z i - z d ≠ 0 := fun h5 => by have := hz i d (by omega) (by omega) (by omega); omega
      rcases Int.mul_eq_zero.1 h3.symm with h5 | h5
      · exact absurd h5 h4
      · exact h5
    have h3 := h x
    rw [h1, h2] at h3
    omega
end P1

/-- `F` is a polynomial in two variables of degree less than `p` in the first and less than `q` in the second variable -/
def Q2 : Nat → Nat → (Int → Int → Int) → Prop
  | 0, _, F => ∀ y v, F y v = 0
  | p + 1, q, F => ∃ c G, P1 q c ∧ Q2 p q G ∧ ∀ y v, F y v = c v + y * G y v
namespace Q2
theorem congr {F G : Int → Int → Int} {q : Nat} (h : ∀ y v, F y v = G y v) : ∀ {p : Nat}, Q2 p q F → Q2 p q G
  | 0, hf => fun y v => (h y v).symm.trans (hf y v)
  | _ + 1, ⟨c, k, hc, hk, e⟩ => ⟨c, k, hc, hk, fun y v => (h y v).symm.trans (e y v)⟩
theorem zero (q : Nat) : ∀ p, Q2 p q fun _ _ => 0
  | 0 => fun _ _ => rfl
  | p + 1 => ⟨fun _ => 0, fun _ _ => 0, P1.zero q, zero q p, fun y v => by simp⟩
theorem of_zero {F : Int → Int → Int} (h : ∀ y v, F y v = 0) (p q : Nat) : Q2 p q F := (zero q p).congr fun y v => (h y v).symm
theorem succ {q : Nat} : ∀ {p : Nat} {F : Int → Int → Int}, Q2 p q F → Q2 (p + 1) q F
  | 0, _, h => of_zero h 1 q
  | _ + 1, _, ⟨c, G, hc, hG, e⟩ => ⟨c, G, hc, hG.succ, e⟩
theorem add {q : Nat} : ∀ {p : Nat} {F G : Int → Int → Int}, Q2 p q F → Q2 p q G → Q2 p q fun y v => F y v + G y v
  | 0, _, _, hf, hg => fun y v => by dsimp only; rw [hf, hg]; rfl
  | _ + 1, _, _, ⟨c, k, hc, hk, e⟩, ⟨c', k', hc', hk', e'⟩ => ⟨fun v => c v + c' v, fun y v => k y v + k' y v, hc.add hc', hk.add hk', fun y v => by dsimp only; rw [e, e']; grind⟩
theorem smul {q : Nat} (a : Int) : ∀ {p : Nat} {F : Int → Int → Int}, Q2 p q F → Q2 p q fun y v => a * F y v
  | 0, _, hf => fun y v => by dsimp only; rw [hf]; simp
  | _ + 1, _, ⟨c, k, hc, hk, e⟩ => ⟨fun v => a * c v, fun y v => a * k y v, hc.smul a, hk.smul a, fun y v => by dsimp only; rw [e]; grind⟩
theorem sub {p q : Nat} {F G : Int → Int → Int} (hF : Q2 p q F) (hG : Q2 p q G) : Q2 p q fun y v => F y v - G y v :=
  (hF.add (hG.smul (-1))).congr fun y v => by grind
/-- for a fixed value of the second variable -/
theorem left {q : Nat} (v : Int) : ∀ {p : Nat} {F : Int → Int → Int}, Q2 p q F → P1 p fun y => F y v
  | 0, _, h => fun y => h y v
  | _ + 1, _, ⟨c, G, _, hG, e⟩ => ⟨c v, fun y => G y v, hG.left v, fun y => e y v⟩
/-- for a fixed value of the first variable -/
theorem right {q : Nat} (y : Int) : ∀ {p : Nat} {F : Int → Int → Int}, Q2 p q F → P1 q fun v => F y v
  | 0, _, h => P1.of_zero (fun v => h y v) q
  | _ + 1, _, ⟨_, _, hc, hG, e⟩ => (hc.add ((hG.right y).smul y)).congr fun v => (e y v).symm
theorem prod {q : Nat} {g : Int → Int} (hg : P1 q g) : ∀ {p : Nat} {f : Int → Int}, P1 p f → Q2 p q fun y v => f y * g v
  | 0, _, hf => fun y v => by dsimp only; rw [hf]; simp
  | _ + 1, _, ⟨c, k, hk, e⟩ => ⟨fun v => c * g v, fun y v => k y * g v, hg.smul c, prod hg hk, fun y v => by dsimp only; rw [e]; grind⟩
/-- division by `y - r` -/
theorem div {q : Nat} (r : Int) : ∀ {p : Nat} {F : Int → Int → Int}, Q2 (p + 1) q F → ∃ G, Q2 p q G ∧ ∀ y v, F y v - F r v = (y - r) * G y v
  | 0, _, ⟨c, k, _, hk, e⟩ => ⟨fun _ _ => 0, zero q 0, fun y v => by dsimp only; rw [e, e, hk, hk]; simp⟩
  | p + 1, _, ⟨c, k, _, hk, e⟩ => by
    obtain ⟨G, hG, h⟩ := hk.div r
    refine ⟨fun y v => k y v + r * G y v, hk.add (hG.smul r).succ, fun y v => ?_⟩
    rw [e, e]
    have := h y v
    grind
end Q2
end BookCrossing.Order
