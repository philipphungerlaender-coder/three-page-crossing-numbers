import BookCrossing.Order.Potential
/-! # Polynomials that vanish at the vertices of an arc

We reduce a statement about all polynomials that vanish at the vertices of an arc to the polynomials that vanish at one more vertex. -/
namespace BookCrossing.Order

theorem mod_inj {m k i j : Nat} (h : (k + i) % m = (k + j) % m) (hi : i < m) (hj : j < m) : i = j := by
  have h1 := Nat.div_add_mod (k + i) m
  have h2 := Nat.div_add_mod (k + j) m
  rw [h] at h1
  rcases Nat.lt_trichotomy ((k + i) / m) ((k + j) / m) with h3 | h3 | h3
  · have := Nat.mul_le_mul_left m (show (k + i) / m + 1 ≤ (k + j) / m from h3); rw [Nat.mul_succ] at this; omega
  · rw [h3] at h1; omega
  · have := Nat.mul_le_mul_left m (show (k + j) / m + 1 ≤ (k + i) / m from h3); rw [Nat.mul_succ] at this; omega

/-- the product of the linear factors with the zeros `z 0, …, z (i - 1)` -/
def lp (z : Nat → Int) : Nat → Int → Int
  | 0, _ => 1
  | i + 1, y => (y - z i) * lp z i y
theorem lp_poly (z : Nat → Int) : ∀ i, P1 (i + 1) (lp z i)
  | 0 => P1.const 1 0
  | i + 1 => (lp_poly z i).lin (z i)
theorem lp_zero {z : Nat → Int} : ∀ {i j : Nat}, j < i → lp z i (z j) = 0
  | i + 1, j, h => by
    rw [lp]
    by_cases e : j = i
    · subst e; simp
    · rw [lp_zero (by omega)]; simp
theorem lp_ne {z : Nat → Int} {y : Int} : ∀ {i : Nat}, (∀ j, j < i → y ≠ z j) → lp z i y ≠ 0
  | 0, _ => by simp [lp]
  | i + 1, h => by
    rw [lp]
    exact fun h1 => (Int.mul_eq_zero.1 h1).elim (fun h2 => h i (by omega) (by omega)) (lp_ne fun j hj => h j (by omega))

theorem Q2.muly {p : Nat} : ∀ {q : Nat} {F : Int → Int → Int}, Q2 q p F → Q2 q (p + 1) fun y v => v * F y v
  | 0, _, h => fun y v => by dsimp only; rw [h y v]; simp
  | _ + 1, _, ⟨c, G, hc, hG, e⟩ => ⟨fun v => v * c v, fun y v => v * G y v, hc.mulx, hG.muly, fun y v => by dsimp only; rw [e]; grind⟩
theorem Q2.swap {q : Nat} : ∀ {p : Nat} {F : Int → Int → Int}, Q2 p q F → Q2 q p fun y v => F v y
  | 0, _, h => of_zero (fun y v => h v y) q 0
  | p + 1, _, ⟨c, G, hc, hG, e⟩ => ((prod (P1.const 1 p) hc).add hG.swap.muly).congr fun y v => by rw [e]; omega

section
variable {p q : Nat} {G : (Int → Int → Int) → Prop} (gadd : ∀ h h', G h → G h' → G fun y v => h y v + h' y v)
  (gcancel : ∀ (c : Int) h, c ≠ 0 → G (fun y v => c * h y v) → G h) {z z' : Nat → Int} {i j : Nat}
include gadd gcancel
/-- two more vertices of the first kind -/
theorem two_same {α β : Int} (hi : i + 1 < p) (hα : ∀ k, k < i → α ≠ z k) (hne : α ≠ β)
    (H1 : ∀ h, Q2 p q h → (∀ k, k < i → ∀ v, h (z k) v = 0) → (∀ k, k < j → ∀ y, h y (z' k) = 0) → (∀ v, h α v = 0) → G h)
    (H2 : ∀ h, Q2 p q h → (∀ k, k < i → ∀ v, h (z k) v = 0) → (∀ k, k < j → ∀ y, h y (z' k) = 0) → (∀ v, h β v = 0) → G h)
    (h : Int → Int → Int) (hh : Q2 p q h) (h1 : ∀ k, k < i → ∀ v, h (z k) v = 0) (h2 : ∀ k, k < j → ∀ y, h y (z' k) = 0) : G h := by
  have hL := lp_poly z i
  have hg : ∀ f, P1 (i + 2) f → Q2 p q fun y v => f y * h α v := fun f hf => Q2.prod (hh.right α) (hf.mono (by omega))
  have a1 : G fun y v => (α - y) * lp z i y * h α v := by
    refine H1 _ (hg _ (hL.lin' α)) (fun k hk v => ?_) (fun k hk y => ?_) fun v => ?_
    · rw [lp_zero hk]; simp
    · rw [h2 k hk]; simp
    · simp
  have a2 : G fun y v => (y - β) * lp z i y * h α v := by
    refine H2 _ (hg _ (hL.lin β)) (fun k hk v => ?_) (fun k hk y => ?_) fun v => ?_
    · rw [lp_zero hk]; simp
    · rw [h2 k hk]; simp
    · simp
  have a3 : G fun y v => lp z i y * h α v := by
    refine gcancel (α - β) _ (by omega) ?_
    have := gadd _ _ a1 a2
    rwa [show (fun y v => (α - y) * lp z i y * h α v + (y - β) * lp z i y * h α v) = fun y v => (α - β) * (lp z i y * h α v) from funext fun y => funext fun v => by grind] at this
  have a4 : G fun y v => lp z i α * h y v - lp z i y * h α v := by
    refine H1 _ ((hh.smul _).sub (hg _ hL.succ)) (fun k hk v => ?_) (fun k hk y => ?_) fun v => ?_
    · rw [lp_zero hk, h1 k hk]; simp
    · rw [h2 k hk, h2 k hk]; simp
    · omega
  refine gcancel (lp z i α) _ (lp_ne hα) ?_
  have := gadd _ _ a4 a3
  rwa [show (fun y v => lp z i α * h y v - lp z i y * h α v + lp z i y * h α v) = fun y v => lp z i α * h y v from funext fun y => funext fun v => by omega] at this
/-- one more vertex of each kind -/
theorem two_mixed {α β : Int} (hi : i < p) (hj : j < q) (hα : ∀ k, k < i → α ≠ z k) (hβ : ∀ k, k < j → β ≠ z' k)
    (H1 : ∀ h, Q2 p q h → (∀ k, k < i → ∀ v, h (z k) v = 0) → (∀ k, k < j → ∀ y, h y (z' k) = 0) → (∀ v, h α v = 0) → G h)
    (H2 : ∀ h, Q2 p q h → (∀ k, k < i → ∀ v, h (z k) v = 0) → (∀ k, k < j → ∀ y, h y (z' k) = 0) → (∀ y, h y β = 0) → G h)
    (HD : G fun y v => lp z i y * lp z' j v) (gsmul : ∀ (c : Int) h, G h → G fun y v => c * h y v)
    (h : Int → Int → Int) (hh : Q2 p q h) (h1 : ∀ k, k < i → ∀ v, h (z k) v = 0) (h2 : ∀ k, k < j → ∀ y, h y (z' k) = 0) : G h := by
  have hL := (lp_poly z i).mono (show i + 1 ≤ p by omega)
  have hL' := (lp_poly z' j).mono (show j + 1 ≤ q by omega)
  have a1 : G fun y v => lp z' j β * (lp z i y * h α v) - h α β * (lp z i y * lp z' j v) := by
    refine H2 _ (((Q2.prod (hh.right α) hL).smul _).sub ((Q2.prod hL' hL).smul _)) (fun k hk v => ?_) (fun k hk y => ?_) fun y => ?_
    · rw [lp_zero hk]; simp
    · rw [lp_zero hk, h2 k hk]; simp
    · grind
  have a2 : G fun y v => lp z i y * h α v := by
    refine gcancel (lp z' j β) _ (lp_ne hβ) ?_
    have := gadd _ _ a1 (gsmul (h α β) _ HD)
    rwa [show (fun y v => lp z' j β * (lp z i y * h α v) - h α β * (lp z i y * lp z' j v) + h α β * (lp z i y * lp z' j v)) = fun y v => lp z' j β * (lp z i y * h α v) from
      funext fun y => funext fun v => by omega] at this
  have a3 : G fun y v => lp z i α * h y v - lp z i y * h α v := by
    refine H1 _ ((hh.smul _).sub (Q2.prod (hh.right α) hL)) (fun k hk v => ?_) (fun k hk y => ?_) fun v => ?_
    · rw [lp_zero hk, h1 k hk]; simp
    · rw [h2 k hk, h2 k hk]; simp
    · omega
  refine gcancel (lp z i α) _ (lp_ne hα) ?_
  have := gadd _ _ a3 a2
  rwa [show (fun y v => lp z i α * h y v - lp z i y * h α v + lp z i y * h α v) = fun y v => lp z i α * h y v from funext fun y => funext fun v => by omega] at this
end
end BookCrossing.Order
