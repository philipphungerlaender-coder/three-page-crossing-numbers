import BookCrossing.Defs
/-!
# Three points on a circle

The positions on the spine are natural numbers. Rotating the circle does not change the order of three points going around the circle.
-/
namespace BookCrossing.Struct
open BookCrossing

/-- Going around the circle, one meets `p, q, r` in this order. -/
def Cyc (p q r : Nat) : Prop := p < q ∧ q < r ∨ q < r ∧ r < p ∨ r < p ∧ p < q
theorem Cyc.rot {p q r : Nat} (h : Cyc p q r) : Cyc q r p := by unfold Cyc at *; omega
theorem Cyc.rot' {p q r : Nat} (h : Cyc p q r) : Cyc r p q := by unfold Cyc at *; omega
theorem cyc_or {p q r : Nat} (h1 : p ≠ q) (h2 : q ≠ r) (h3 : p ≠ r) : Cyc p q r ∨ Cyc p r q := by unfold Cyc; omega
theorem Cyc.not {p q r : Nat} (h : Cyc p q r) : ¬ Cyc p r q := by unfold Cyc at *; omega
theorem Cyc.ne {p q r : Nat} (h : Cyc p q r) : p ≠ q ∧ q ≠ r ∧ p ≠ r := by unfold Cyc at h; omega

/-- The chords `x y` and `u v` cross if `u` and `v` are on different sides of the chord `x y`. -/
theorem alternate_iff {x y u v : Nat} (_ : x ≠ y) (h2 : u ≠ x) (h3 : u ≠ y) (h4 : v ≠ x) (h5 : v ≠ y) : Alternate x y u v ↔ ¬ (Cyc x u y ↔ Cyc x v y) := by
  unfold Alternate Cyc; omega

/-- position after a rotation of the circle that moves `z` to `0`; all positions are smaller than `Z` -/
def turn (Z z p : Nat) : Nat := if z ≤ p then p - z else p + Z - z
theorem turn_cyc {Z z p q r : Nat} (hz : z < Z) (hp : p < Z) (hq : q < Z) (hr : r < Z) : Cyc (turn Z z p) (turn Z z q) (turn Z z r) ↔ Cyc p q r := by
  unfold turn Cyc
  split <;> split <;> split <;> omega
theorem turn_self (Z z : Nat) : turn Z z z = 0 := by unfold turn; simp
theorem turn_inj {Z z p q : Nat} (hz : z < Z) (hp : p < Z) (hq : q < Z) (h : turn Z z p = turn Z z q) : p = q := by
  unfold turn at h; split at h <;> split at h <;> omega
theorem turn_lt {Z z p : Nat} (hz : z < Z) (hp : p < Z) : turn Z z p < Z := by unfold turn; split <;> omega
/-- from the point that was moved to `0`, the order on the line is the order on the circle -/
theorem turn_lt_iff {Z z p q : Nat} (hz : z < Z) (hp : p < Z) (hq : q < Z) (hpz : p ≠ z) : turn Z z p < turn Z z q ↔ Cyc z p q := by
  unfold turn Cyc; split <;> split <;> omega

/-- slots counted from another slot -/
theorem slot_cyc : ∀ s, s < 6 → ∀ a, a < 6 → ∀ b, b < 6 → ∀ c, c < 6 → (Cyc ((a + 6 - s) % 6) ((b + 6 - s) % 6) ((c + 6 - s) % 6) ↔ Cyc a b c) := by
  intro s hs a ha b hb c hc
  unfold Cyc; omega
end BookCrossing.Struct
