import BookCrossing.Weighted.Part3
/-! Exchange of two pages in a packed table over all partitions, computed with few operations on large numbers. -/
namespace BookCrossing.Weighted
open BookCrossing.Cyclic
open BookCrossing BookCrossing.Check
open BookCrossing.Num (split_mod split_div W W_pos W_succ upd pack pack_add pack_smul pack_ones pack_const pack_congr pack_lt Local)

theorem upd_same (f : Nat → Nat) (d x y : Nat) : upd (upd f d x) d y = upd f d y := by
  funext i; unfold upd; by_cases h : i = d
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]
theorem upd_comm (f : Nat → Nat) {d e : Nat} (h : d ≠ e) (x y : Nat) : upd (upd f d x) e y = upd (upd f e y) d x := by
  funext i; unfold upd
  by_cases h1 : i = e
  · have h2 : i ≠ d := fun h2 => h (h2.symm.trans h1)
    rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left h1]
  · rw [ite_eq_right h1, ite_eq_right h1]
theorem upd_at (f : Nat → Nat) (d x : Nat) : upd f d x d = x := by simp [upd]
theorem upd_ne (f : Nat → Nat) {d e : Nat} (h : e ≠ d) (x : Nat) : upd f d x e = f e := by simp [upd, h]

/-- only partitions with values below 3 matter -/
theorem pack_congr3 {b : Nat} : ∀ {d : Nat} {F G : (Nat → Nat) → Nat}, (∀ f, (∀ i, i < d → f i < 3) → F f = G f) → pack b d F = pack b d G
  | 0, _, _, h => h _ fun i hi => absurd hi (Nat.not_lt_zero i)
  | d + 1, F, G, h => by
    have key : ∀ q, q < 3 → pack b d (fun f => F (upd f d q)) = pack b d fun f => G (upd f d q) := fun q hq =>
      pack_congr3 fun f hf => h _ fun i hi => by
        by_cases e : i = d
        · rw [e, upd_at]; exact hq
        · rw [upd_ne f e]; exact hf i (by omega)
    simp only [pack]
    rw [key 0 (by decide), key 1 (by decide), key 2 (by decide)]
theorem third_pack {b d : Nat} {F : (Nat → Nat) → Nat} (h : ∀ f, F f < 2 ^ b) : ∀ q, q < 3 → third b d (pack b (d + 1) F) q = pack b d fun f => F (upd f d q)
  | 0, _ => split_mod (pack_lt b d _ fun f => h _)
  | 1, _ => by
    show (pack b d (fun f => F (upd f d 0)) + W b d * (pack b d (fun f => F (upd f d 1)) + W b d * pack b d (fun f => F (upd f d 2)))) / W b d % W b d = _
    rw [split_div (pack_lt b d _ fun f => h _), split_mod (pack_lt b d _ fun f => h _)]
  | 2, _ => by
    show (pack b d (fun f => F (upd f d 0)) + W b d * (pack b d (fun f => F (upd f d 1)) + W b d * pack b d (fun f => F (upd f d 2)))) / W b d / W b d = _
    rw [split_div (pack_lt b d _ fun f => h _), split_div (pack_lt b d _ fun f => h _)]
/-- entries of a packed function -/
theorem fld3_pack (b : Nat) : ∀ (d : Nat) (F : (Nat → Nat) → Nat), (∀ f, F f < 2 ^ b) → Local d F → ∀ f, (∀ i, i < d → f i < 3) → fld3 b d (pack b d F) f = F f
  | 0, F, _, l, f, _ => l _ _ fun i hi => absurd hi (Nat.not_lt_zero i)
  | d + 1, F, h, l, f, hf => by
    show fld3 b d (third b d (pack b (d + 1) F) (f d)) f = F f
    rw [third_pack h (f d) (hf d (Nat.lt_succ_self d)), fld3_pack b d (fun g => F (upd g d (f d))) (fun g => h _) (Num.local_upd l (f d)) f fun i hi => hf i (Nat.lt_succ_of_lt hi)]
    apply l; intro i _
    by_cases e : i = d
    · rw [e, upd_at]
    · rw [upd_ne f e]

/-- the digits with `f j = q` stand `q` places of size `W b j` higher than those with `f j = 0` -/
theorem pack_shift (b j q : Nat) (hq : q < 3) : ∀ (d : Nat) (G : (Nat → Nat) → Nat), j < d →
    pack b d (fun f => bif f j == q then G f else 0) = W b j ^ q * pack b d fun f => bif f j == 0 then G (upd f j q) else 0
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | d + 1, G, h => by
    simp only [pack]
    by_cases e : j = d
    · subst e
      have z : pack b j (fun _ => 0) = 0 := by rw [pack_const]; simp
      simp only [upd_at, upd_same]
      match q, hq with
      | 0, _ | 1, _ | 2, _ => simp [z]; try rw [Nat.pow_two]; try simp [Nat.mul_assoc]
    · have u : ∀ (f : Nat → Nat) r, upd f d r j = f j := fun f r => upd_ne f e r
      have c : ∀ (f : Nat → Nat) r, upd (upd f d r) j q = upd (upd f j q) d r := fun f r => upd_comm f (Ne.symm e) r q
      simp only [u, c]
      have ih := fun r => pack_shift b j q hq d (fun f => G (upd f d r)) (by omega)
      rw [ih 0, ih 1, ih 2]
      generalize W b j ^ q = w
      generalize W b d = v
      grind

/-- exchange of the values `p` and `p + 1` -/
def swp (p x : Nat) : Nat := if x = p then p + 1 else if x = p + 1 then p else x
/-- the third value -/
def oth (p : Nat) : Nat := bif Nat.beq p 0 then 2 else 0
/-- the table for which the values `p` and `p + 1` of the element `j` are exchanged -/
noncomputable def swpN (b m p j x : Nat) : Nat :=
  Nat.add (Nat.land x (msk b j (oth p) m)) (Nat.add (Nat.shiftRight (Nat.land x (msk b j (Nat.succ p) m)) (Nat.mul b (Nat.pow 3 j))) (Nat.shiftLeft (Nat.land x (msk b j p m)) (Nat.mul b (Nat.pow 3 j))))
theorem swpN_eq {b m p j : Nat} (hp : p < 2) (hj : j < m) {F : (Nat → Nat) → Nat} (hF : ∀ f, F f < 2 ^ b) :
    swpN b m p j (pack b m F) = pack b m fun f => F (upd f j (swp p (f j))) := by
  have ho : oth p < 3 := by match p, hp with | 0, _ | 1, _ => decide
  unfold swpN
  rw [land_msk hj ho hF, land_msk hj (show Nat.succ p < 3 by omega) hF, land_msk hj (show p < 3 by omega) hF]
  have k1 := pack_shift b j (p + 1) (by omega) m F hj
  have k2 := pack_shift b j p (by omega) m (fun f => F (upd f j (p + 1))) hj
  have k3 := pack_shift b j p (by omega) m F hj
  have k4 := pack_shift b j (p + 1) (by omega) m (fun f => F (upd f j p)) hj
  simp only [upd_same] at k2 k4
  have w0 := W_pos b j
  have e1 : pack b m (fun f => bif f j == p + 1 then F f else 0) = W b j * pack b m fun f => bif f j == p then F (upd f j (p + 1)) else 0 := by
    rw [k1, k2, Nat.pow_succ, Nat.mul_comm (W b j ^ p), Nat.mul_assoc]
  have e2 : pack b m (fun f => bif f j == p + 1 then F (upd f j p) else 0) = W b j * pack b m fun f => bif f j == p then F f else 0 := by
    rw [k4, k3, Nat.pow_succ, Nat.mul_comm (W b j ^ p), Nat.mul_assoc]
  have s1 : Nat.shiftRight (pack b m fun f => bif f j == p + 1 then F f else 0) (Nat.mul b (Nat.pow 3 j)) = pack b m fun f => bif f j == p then F (upd f j (p + 1)) else 0 := by
    rw [e1]
    show (W b j * _) >>> (b * 3 ^ j) = _
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.mul_div_cancel_left _ w0
  have s2 : Nat.shiftLeft (pack b m fun f => bif f j == p then F f else 0) (Nat.mul b (Nat.pow 3 j)) = pack b m fun f => bif f j == p + 1 then F (upd f j p) else 0 := by
    rw [e2]
    show _ <<< (b * 3 ^ j) = _
    rw [Nat.shiftLeft_eq, Nat.mul_comm]; rfl
  have s1' : Nat.shiftRight (pack b m fun f => bif f j == Nat.succ p then F f else 0) (Nat.mul b (Nat.pow 3 j)) = pack b m fun f => bif f j == p then F (upd f j (p + 1)) else 0 := s1
  rw [s1', s2]
  show pack b m (fun f => bif f j == oth p then F f else 0) + (pack b m (fun f => bif f j == p then F (upd f j (p + 1)) else 0) + pack b m (fun f => bif f j == p + 1 then F (upd f j p) else 0)) = _
  rw [← pack_add, ← pack_add]
  apply pack_congr3; intro f hf
  have h3 := hf j hj
  have self : ∀ x, f j = x → upd f j x = f := by
    intro x hx; funext i; by_cases e : i = j
    · rw [e, upd_at, hx]
    · rw [upd_ne f e]
  match p, hp with
  | 0, _ =>
    match hx : f j, h3 with
    | 0, _ => simp [oth, swp]
    | 1, _ => simp [oth, swp]
    | 2, _ => simp [oth, swp, self 2 hx]
  | 1, _ =>
    match hx : f j, h3 with
    | 0, _ => simp [oth, swp, self 0 hx]
    | 1, _ => simp [oth, swp]
    | 2, _ => simp [oth, swp]
/-- exchange for all elements below `n` -/
noncomputable def permN (b m p x : Nat) (n : Nat) : Nat := Nat.rec (motive := fun _ => Nat) x (fun j ih => swpN b m p j ih) n
theorem permN_eq {b m p : Nat} (hp : p < 2) {F : (Nat → Nat) → Nat} (hF : ∀ f, F f < 2 ^ b) : ∀ n, n ≤ m →
    permN b m p (pack b m F) n = pack b m fun f => F fun i => if i < n then swp p (f i) else f i
  | 0, _ => by
    show pack b m F = _
    apply pack_congr; intro f; congr 1
  | n + 1, h => by
    show swpN b m p n (permN b m p (pack b m F) n) = _
    rw [permN_eq hp hF n (by omega), swpN_eq hp (by omega) fun f => hF _]
    apply pack_congr; intro f; congr 1; funext i
    by_cases e : i = n
    · subst e; rw [ite_eq_right (Nat.lt_irrefl _), ite_eq_left (Nat.lt_succ_self _), upd_at]
    · rw [upd_ne f e]
      by_cases h1 : i < n
      · rw [ite_eq_left h1, ite_eq_left (by omega)]
      · rw [ite_eq_right h1, ite_eq_right (by omega)]
/-- a table that does not change is invariant -/
theorem permN_sound {b m p x : Nat} (hp : p < 2) (hx : x < W b m) (h : Nat.beq (permN b m p x m) x = true) (f : Nat → Nat) (hf : ∀ i, i < m → f i < 3) :
    fld3 b m x (fun i => swp p (f i)) = fld3 b m x f := by
  have h1 : permN b m p x m = x := Nat.eq_of_beq_eq_true h
  have h2 := permN_eq (m := m) hp (F := fld3 b m x) (fun f => fld3_lt b m x f hx) m (Nat.le_refl _)
  rw [pack_fld3 b m x hx, h1] at h2
  have lx : Local m (fld3 b m x) := fun f f' e => fld3_congr b m x f f' e
  have h3 := fld3_pack b m (fun f => fld3 b m x fun i => if i < m then swp p (f i) else f i) (fun f => fld3_lt b m x _ hx)
    (fun f f' e => fld3_congr b m x _ _ fun i hi => by rw [ite_eq_left hi, ite_eq_left hi, e i hi]) f hf
  rw [← h2] at h3
  rw [h3]
  exact fld3_congr b m x _ _ fun i hi => by rw [ite_eq_left hi]
end BookCrossing.Weighted
