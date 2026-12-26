import BookCrossing.Flag.PackZ
/-! Digits can be selected and moved by `land` and shifts, many of them in one step.
A number `N m d F f` has the digits `F g`, where the variables `i < d` with `m i` run through all pages and the other ones keep the value `f i`. The variable `i` belongs to the distance `2 ^ (48 * 3 ^ i)`. -/
namespace BookCrossing.Flag
open BookCrossing BookCrossing.Num

def N (m : Nat → Bool) : Nat → ((Nat → Nat) → Nat) → (Nat → Nat) → Nat
  | 0, F, f => F f
  | d + 1, F, f => bif m d then N m d F (upd f d 0) + W 48 d * (N m d F (upd f d 1) + W 48 d * N m d F (upd f d 2)) else N m d F f

/-- only the values of `F` for functions that agree with `f` on the fixed variables are used -/
theorem N_congr {m : Nat → Bool} : ∀ (d : Nat) {F G : (Nat → Nat) → Nat} {f : Nat → Nat}, (∀ g, (∀ j, (m j = false ∨ d ≤ j) → g j = f j) → F g = G g) → N m d F f = N m d G f
  | 0, _, _, f, h => h f fun _ _ => rfl
  | d + 1, F, G, f, h => by
    have key : ∀ x, m d = true → N m d F (upd f d x) = N m d G (upd f d x) := fun x hm => N_congr d fun g hg => h g fun j hj => by
      have hjd : j ≠ d := by
        rcases hj with hj | hj
        · intro e; rw [e, hm] at hj; cases hj
        · omega
      have h1 := hg j (by
        rcases hj with hj | hj
        · exact Or.inl hj
        · exact Or.inr (by omega))
      rw [h1, upd_ne hjd]
    have key0 : N m d F f = N m d G f ∨ m d = true := by
      cases hm : m d
      · refine Or.inl (N_congr d fun g hg => h g fun j hj => hg j ?_)
        rcases hj with hj | hj
        · exact Or.inl hj
        · exact Or.inr (by omega)
      · exact Or.inr rfl
    simp only [N]
    cases hm : m d
    · rcases key0 with h0 | h0
      · exact h0
      · rw [hm] at h0; cases h0
    · simp only [Bool.cond_true]; rw [key 0 hm, key 1 hm, key 2 hm]
theorem N_ext_fun {m : Nat → Bool} {d : Nat} {F G : (Nat → Nat) → Nat} {f : Nat → Nat} (h : ∀ g, F g = G g) : N m d F f = N m d G f := N_congr d fun g _ => h g
theorem N_mcongr {m m' : Nat → Bool} : ∀ (d : Nat), (∀ j, j < d → m j = m' j) → ∀ F f, N m d F f = N m' d F f
  | 0, _, _, _ => rfl
  | d + 1, h, F, f => by
    have ih := N_mcongr d (fun j hj => h j (by omega))
    simp only [N, h d (by omega), ih]
theorem N_lt {m : Nat → Bool} {F : (Nat → Nat) → Nat} (hF : ∀ g, F g < 2 ^ 48) : ∀ (d : Nat) (f : Nat → Nat), N m d F f < W 48 d
  | 0, f => by simpa [N, W] using hF f
  | d + 1, f => by
    have ih := N_lt hF (m := m) d
    rw [W_succ]
    simp only [N]
    cases m d
    · refine Nat.lt_of_lt_of_le (ih f) ?_
      exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (W_pos _ _) (W_pos _ _))
    · exact three_lt (ih _) (ih _) (ih _)
theorem N_smul {m : Nat → Bool} (c : Nat) : ∀ (d : Nat) (F : (Nat → Nat) → Nat) (f : Nat → Nat), N m d (fun g => c * F g) f = c * N m d F f
  | 0, _, _ => rfl
  | d + 1, F, f => by
    simp only [N, N_smul c d]
    cases m d
    · rfl
    · simp only [Bool.cond_true]; generalize W 48 d = w; grind
theorem N_zero {m : Nat → Bool} (d : Nat) (f : Nat → Nat) : N m d (fun _ => 0) f = 0 := by
  have h := N_smul (m := m) 0 d (fun _ => 0) f
  simpa using h
theorem N_add {m : Nat → Bool} : ∀ (d : Nat) (F G : (Nat → Nat) → Nat) (f : Nat → Nat), N m d (fun g => F g + G g) f = N m d F f + N m d G f
  | 0, _, _, _ => rfl
  | d + 1, F, G, f => by
    simp only [N, N_add d]
    cases m d
    · rfl
    · simp only [Bool.cond_true]; generalize W 48 d = w; grind
theorem N_upd {m : Nat → Bool} {i : Nat} (hi : m i = false) (x : Nat) : ∀ (d : Nat) (F : (Nat → Nat) → Nat) (f : Nat → Nat), N m d F (upd f i x) = N m d (fun g => F (upd g i x)) f
  | 0, _, _ => rfl
  | d + 1, F, f => by
    simp only [N]
    cases hm : m d
    · exact N_upd hi x d F f
    · have hd : i ≠ d := by intro e; rw [e, hm] at hi; cases hi
      simp only [Bool.cond_true, upd_comm hd, N_upd hi x d]

def del (m : Nat → Bool) (i : Nat) : Nat → Bool := fun j => m j && !(Nat.beq j i)
def ins (m : Nat → Bool) (i : Nat) : Nat → Bool := fun j => m j || Nat.beq j i
theorem beq_ne {i j : Nat} (h : i ≠ j) : Nat.beq i j = false := by
  cases e : Nat.beq i j
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem del_self (m : Nat → Bool) (i : Nat) : del m i i = false := by simp [del, Nat.beq_refl]
theorem del_ne (m : Nat → Bool) {i j : Nat} (h : j ≠ i) : del m i j = m j := by simp [del, beq_ne h]
/-- the sum over the values of one variable is taken out -/
theorem N_ext {m : Nat → Bool} {i : Nat} (hm : m i = true) : ∀ (d : Nat), i < d → ∀ (F : (Nat → Nat) → Nat) (f : Nat → Nat),
    N m d F f = N (del m i) d F (upd f i 0) + W 48 i * (N (del m i) d F (upd f i 1) + W 48 i * N (del m i) d F (upd f i 2))
  | 0, h, _, _ => absurd h (Nat.not_lt_zero _)
  | d + 1, h, F, f => by
    by_cases e : i = d
    · subst e
      have h1 : ∀ g, N m i F g = N (del m i) i F g := N_mcongr i (fun j hj => (del_ne m (by omega)).symm) F
      simp only [N, hm, del_self, Bool.cond_true, Bool.cond_false, h1]
    · have hi : i < d := by omega
      have ih := N_ext hm d hi F
      have hd : del m i d = m d := del_ne m (fun c => e c.symm)
      simp only [N, hd]
      cases m d
      · exact ih f
      · simp only [Bool.cond_true, ih, upd_comm e]
        generalize W 48 d = w
        generalize W 48 i = u
        grind

theorem land_join {w a b a' b' : Nat} (k : Nat) (hw : w = 2 ^ k) (ha : a < w) (ha' : a' < w) : (a + w * b) &&& (a' + w * b') = (a &&& a') + w * (b &&& b') := by
  have m1 : (a + w * b) % w = a := split_mod ha
  have m2 : (a' + w * b') % w = a' := split_mod ha'
  have d1 : (a + w * b) / w = b := split_div ha
  have d2 : (a' + w * b') / w = b' := split_div ha'
  have e1 : ((a + w * b) &&& (a' + w * b')) % w = a &&& a' := by rw [hw, Nat.and_mod_two_pow, ← hw, m1, m2]
  have e2 : ((a + w * b) &&& (a' + w * b')) / w = b &&& b' := by rw [hw, Nat.and_div_two_pow, ← hw, d1, d2]
  have := Nat.mod_add_div ((a + w * b) &&& (a' + w * b')) w
  rw [e1, e2] at this; exact this.symm
theorem N_and {m : Nat → Bool} {F G : (Nat → Nat) → Nat} (hF : ∀ g, F g < 2 ^ 48) (hG : ∀ g, G g < 2 ^ 48) : ∀ (d : Nat) (f : Nat → Nat), N m d F f &&& N m d G f = N m d (fun g => F g &&& G g) f
  | 0, _ => rfl
  | d + 1, f => by
    have ih := N_and (m := m) hF hG d
    simp only [N]
    cases m d
    · exact ih f
    · simp only [Bool.cond_true]
      rw [land_join (w := W 48 d) (48 * 3 ^ d) rfl (N_lt hF d _) (N_lt hG d _), land_join (w := W 48 d) (48 * 3 ^ d) rfl (N_lt hF d _) (N_lt hG d _), ih, ih, ih]

/-- all digits below `2 ^ 48` -/
def msk : Nat := 281474976710655
theorem and_msk {a : Nat} (h : a < 2 ^ 48) : a &&& msk = a := by
  have h1 := Nat.and_two_pow_sub_one_eq_mod a 48
  rw [Nat.mod_eq_of_lt h] at h1
  exact h1
/-- the part of the digits at one value of the variable `i` -/
theorem N_sel {m : Nat → Bool} {i d : Nat} (hm : m i = true) (hi : i < d) (G : (Nat → Nat) → Nat) (f : Nat → Nat) {a : Nat} (ha : a < 3) :
    N m d (fun g => if g i = a then G g else 0) f = 2 ^ (48 * 3 ^ i * a) * N (del m i) d G (upd f i a) := by
  have key : ∀ x, N (del m i) d (fun g => if g i = a then G g else 0) (upd f i x) = if x = a then N (del m i) d G (upd f i x) else 0 := by
    intro x
    have h1 : N (del m i) d (fun g => if g i = a then G g else 0) (upd f i x) = N (del m i) d (fun g => if x = a then G g else 0) (upd f i x) :=
      N_congr d fun g hg => by
        have := hg i (Or.inl (del_self m i))
        rw [upd_self] at this
        simp only [this]
    rw [h1]
    by_cases e : x = a
    · simp only [e, ite_true]
    · simp only [e, ite_false]; exact N_zero d _
  rw [N_ext hm d hi, key, key, key]
  have hw : W 48 i = 2 ^ (48 * 3 ^ i) := rfl
  rw [Nat.pow_mul, ← hw]
  match a, ha with
  | 0, _ => simp
  | 1, _ => simp
  | 2, _ => simp [Nat.pow_succ, Nat.mul_assoc]

def sp (e : Nat) : Nat := Nat.mul 48 (Nat.pow 3 e)
/-- the digits of `X` that belong to one value of a variable, for `w = 48 * 3 ^ i * a`; `M` is the mask for the other variables -/
def cp (w M X : Nat) : Nat := Nat.shiftRight (Nat.land X (Nat.shiftLeft M w)) w
theorem cp_eq {m : Nat → Bool} {i d : Nat} (hm : m i = true) (hi : i < d) {F : (Nat → Nat) → Nat} (hF : ∀ g, F g < 2 ^ 48) (f : Nat → Nat) {a : Nat} (ha : a < 3) :
    cp (Nat.mul (sp i) a) (N (del m i) d (fun _ => msk) f) (N m d F f) = N (del m i) d (fun g => F (upd g i a)) f := by
  have h0 : ∀ g : Nat → Nat, (if g i = a then msk else 0) < 2 ^ 48 := fun g => by split <;> decide
  have h1 : N (del m i) d (fun _ => msk) f <<< (48 * 3 ^ i * a) = N m d (fun g => if g i = a then msk else 0) f := by
    rw [N_sel hm hi (fun _ => msk) f ha, N_upd (del_self m i), Nat.shiftLeft_eq, Nat.mul_comm]
  have h2 : ∀ g : Nat → Nat, F g &&& (if g i = a then msk else 0) = if g i = a then F g else 0 := fun g => by
    split
    · exact and_msk (hF g)
    · exact Nat.and_zero _
  show ((N m d F f) &&& (N (del m i) d (fun _ => msk) f <<< (48 * 3 ^ i * a))) >>> (48 * 3 ^ i * a) = _
  rw [h1, N_and hF h0, N_ext_fun h2, N_sel hm hi F f ha, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide)), N_upd (del_self m i)]

/-- `x + 2 ^ s * (y + 2 ^ s * z)` -/
def jo (s x y z : Nat) : Nat := Nat.add x (Nat.shiftLeft (Nat.add y (Nat.shiftLeft z s)) s)
theorem jo_eq (e x y z : Nat) : jo (sp e) x y z = x + W 48 e * (y + W 48 e * z) := by
  show x + (y + z <<< (48 * 3 ^ e)) <<< (48 * 3 ^ e) = x + 2 ^ (48 * 3 ^ e) * (y + 2 ^ (48 * 3 ^ e) * z)
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.mul_comm z, Nat.mul_comm (y + _)]
theorem N_join {m : Nat → Bool} {e d : Nat} (hm : m e = false) (he : e < d) (G : (Nat → Nat) → Nat) (f : Nat → Nat) :
    jo (sp e) (N m d (fun g => G (upd g e 0)) f) (N m d (fun g => G (upd g e 1)) f) (N m d (fun g => G (upd g e 2)) f) = N (ins m e) d G f := by
  have h1 : ins m e e = true := by simp [ins, Nat.beq_refl]
  have h2 : del (ins m e) e = m := by
    funext j
    by_cases c : j = e
    · subst c; rw [del_self, hm]
    · rw [del_ne _ c]; simp [ins, beq_ne c]
  rw [N_ext h1 d he, h2, jo_eq, N_upd hm, N_upd hm, N_upd hm]
end BookCrossing.Flag
