import BookCrossing.Order.Newton
/-! # The positivity lemma

Let `ω j`, `j < n`, be polynomials of degree less than `q` with `∑ j, f (x j) ω j = 0` for all polynomials `f` of degree at most `q`, where `x j = X j` with `X ≥ q`.
If `∑ j < l, (x j - x l) ω j (x l) ω l (x j) = 0`, then all `ω j` vanish. -/
namespace BookCrossing.Order

theorem T_mul (c : Int) (F : Nat → Int) : ∀ n i, T n i (fun k => c * F k) = c * T n i F
  | 0, _ => by simp [T]
  | n + 1, i => by simp only [T, T_mul c F n]; grind
theorem T_nonneg {F : Nat → Int} (h : ∀ k, 0 ≤ F k) : ∀ n i, 0 ≤ T n i F
  | 0, _ => Int.le_refl _
  | n + 1, i => Int.add_nonneg (h i) (T_nonneg h n (i + 1))
theorem T_nonneg_zero {F : Nat → Int} (h : ∀ k, 0 ≤ F k) : ∀ n i, T n i F = 0 → ∀ k, i ≤ k → k < i + n → F k = 0
  | 0, _, _, k, h1, h2 => absurd h2 (by omega)
  | n + 1, i, h0, k, h1, h2 => by
    have h3 := h i
    have h4 := T_nonneg h n (i + 1)
    rw [T] at h0
    by_cases e : k = i
    · subst e; omega
    · exact T_nonneg_zero h n (i + 1) (by omega) k (by omega) (by omega)
theorem S_T (n : Nat) (F : Nat → Nat → Int) : ∀ m i, S n (fun j => T m i (F j)) = T m i fun k => S n fun j => F j k
  | 0, _ => S_zero n
  | m + 1, i => by simp only [T]; rw [S_add, S_T n F m (i + 1)]
theorem T_congr {F G : Nat → Int} (h : ∀ k, F k = G k) (n i : Nat) : T n i F = T n i G := by rw [funext h]

theorem Off_symm (s t : Nat) (f g : Nat → Int) : ∀ n i, Off n i s t f g = - Off n i t s g f
  | 0, _ => rfl
  | n + 1, i => by simp only [Off]; rw [Off_symm s t f g n (i + 1)]; omega
theorem B_symm (s t : Nat) (f g : Nat → Int) (n i : Nat) : B n i s t f g = B n i t s g f := by
  unfold B
  rw [Off_symm s t f g, T_congr (G := fun k => ((t : Int) + s + 2 * k) * rr k t * rr k s * g k * f k) fun k => by grind]
  grind
theorem ph_nil (f : Nat → Int) {k : Nat} (h : 1 ≤ k) : ph 0 f k = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp [ph, rr_nil]
theorem Off_nil (s : Nat) (f g : Nat → Int) : ∀ n i, 1 ≤ i → Off n i s 0 f g = 0
  | 0, _, _ => rfl
  | n + 1, i, h => by
    simp only [Off]
    rw [Off_nil s f g n (i + 1) (by omega), ph_nil f h, T_eq_zero (F := ph 0 f) fun k hk => ph_nil f (by omega)]
    simp
/-- the value of the form when the second vertex enters -/
theorem B_nil (s : Nat) (f g : Nat → Int) (d : Nat) : B (d + 1) 0 s 0 f g = s * (f 0 * T (d + 1) 0 (ph s g)) := by
  simp only [B, Off, T]
  rw [Off_nil s f g d _ (by omega), T_eq_zero (F := ph 0 f) fun k hk => ph_nil f (by omega), T_eq_zero (n := d) (F := fun k => ((s : Int) + (0 : Nat) + 2 * k) * rr k s * rr k 0 * f k * g k) fun k hk => by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp [rr_nil]]
  simp [ph, sg, rr_zero]
  grind

/-- the sign of `l - j` -/
def tt (j l : Nat) : Int := if j < l then 1 else if l < j then -1 else 0

/-- polynomials at the points `X j` that satisfy the moment conditions -/
structure Fam (n d X : Nat) (ω : Nat → Int → Int) : Prop where
  poly : ∀ j, j < n → P1 (d + 1) (ω j)
  mom : ∀ f, P1 (d + 2) f → ∀ v, S n (fun j => f (X * j) * ω j v) = 0

/-- a term of the quadratic form -/
def term (X : Nat) (ω : Nat → Int → Int) (j l : Nat) : Int := tt j l * (((X : Int) * j - X * l) * (ω j (X * l) * ω l (X * j)))
theorem term_symm (X : Nat) (ω : Nat → Int → Int) (j l : Nat) : term X ω j l = term X ω l j := by
  unfold term tt
  split <;> split <;> first | omega | (rename_i h _; grind) | grind

variable {n d X : Nat} {ω : Nat → Int → Int}
/-- the differences of `ω j` at `u` -/
def df (ω : Nat → Int → Int) (u : Int) (j k : Nat) : Int := dd k (ω j) u
theorem enter (hω : ∀ j, j < n → P1 (d + 1) (ω j)) {j l : Nat} (hl : l < n) (h : X * j ≤ X * l) (hX : 1 ≤ X) :
    B (d + 1) 0 (X * l - X * j) 0 (df ω (X * l : Nat) j) (df ω (X * l : Nat) l) = - term X ω j l := by
  have h1 : j ≤ l := Nat.le_of_mul_le_mul_left h (by omega)
  have h2 := newton (hω l hl) (X * j : Nat) (X * l - X * j)
  rw [show ((X * j : Nat) : Int) + ((X * l - X * j : Nat) : Int) = (X * l : Nat) by omega] at h2
  rw [B_nil]
  unfold df
  rw [h2]
  have h3 : ((X * l - X * j : Nat) : Int) = X * l - X * j := by rw [Int.natCast_sub h]; push_cast; rfl
  rw [h3]
  unfold term tt
  simp only [dd]
  push_cast
  by_cases e : j < l
  · rw [ite_eq_left e]; grind
  · have : j = l := by omega
    subst this; simp

/-- the form at time `u` -/
def pot (d X : Nat) (ω : Nat → Int → Int) (u j l : Nat) : Int :=
  if X * j ≤ u ∧ X * l ≤ u then B (d + 1) 0 (u - X * j) (u - X * l) (df ω u j) (df ω u l) else - term X ω j l
/-- the contribution of the vertex `j` to the square with the number `k` at time `u` -/
def part (X : Nat) (ω : Nat → Int → Int) (u k j : Nat) : Int :=
  if X * j ≤ u then df ω u j k * rr k (u - X * j + 1) + df ω u j (k + 1) * rr (k + 1) (u - X * j + 1) else 0
theorem nx_df (ω : Nat → Int → Int) (u : Nat) (j : Nat) : nx (df ω u j) = df ω (u + 1 : Nat) j := funext fun k => by
  simp only [nx, df, dd]; push_cast; omega
theorem pot_enter (hω : ∀ j, j < n → P1 (d + 1) (ω j)) {j l : Nat} (hj : j < n) (hl : l < n) (hX : 1 ≤ X) {u : Nat} (h1 : X * j ≤ u) (h2 : X * l ≤ u) (h3 : u = X * j ∨ u = X * l) :
    pot d X ω u j l = - term X ω j l := by
  unfold pot
  rw [ite_eq_left ⟨h1, h2⟩]
  rcases h3 with rfl | rfl
  · rw [Nat.sub_self, B_symm, enter hω hj h2 hX, term_symm]
  · rw [Nat.sub_self, enter hω hl h1 hX]
theorem pot_step (hω : ∀ j, j < n → P1 (d + 1) (ω j)) {j l : Nat} (hj : j < n) (hl : l < n) (hX : 1 ≤ X) (u : Nat) :
    pot d X ω (u + 1) j l = pot d X ω u j l + 2 * T (d + 1) 0 fun k => ((k : Int) + 1) * (part X ω u k j * part X ω u k l) := by
  by_cases h : X * j ≤ u ∧ X * l ≤ u
  · have h1 := B_step (u - X * j) (u - X * l) (df ω u j) (df ω u l) (d + 1) 0 (dd_zero (hω j hj) (by omega) _) (dd_zero (hω l hl) (by omega) _)
    rw [nx_df, nx_df, rr_zero, rr_zero, rr_zero, rr_zero, ← Nat.sub_add_comm h.1, ← Nat.sub_add_comm h.2] at h1
    unfold pot
    rw [ite_eq_left (by omega), ite_eq_left h, h1]
    have h2 : En (d + 1) 0 (u - X * j) (u - X * l) (df ω u j) (df ω u l) = T (d + 1) 0 fun k => ((k : Int) + 1) * (part X ω u k j * part X ω u k l) :=
      T_congr (fun k => by unfold part; rw [ite_eq_left h.1, ite_eq_left h.2]; exact Int.mul_assoc ..) _ _
    rw [h2]; simp
  · rw [T_eq_zero fun k _ => by
      unfold part
      by_cases h1 : X * j ≤ u
      · rw [ite_eq_right (c := X * l ≤ u) fun h2 => h ⟨h1, h2⟩]; simp
      · rw [ite_eq_right h1]; simp]
    have h1 : pot d X ω u j l = - term X ω j l := ite_eq_right h
    rw [h1]
    by_cases h2 : X * j ≤ u + 1 ∧ X * l ≤ u + 1
    · rw [pot_enter hω hj hl hX h2.1 h2.2 (by omega)]; simp
    · unfold pot; rw [ite_eq_right h2]; simp

/-! ### The form vanishes after the last point -/
theorem Fam.mom_dd (h : Fam n d X ω) {f : Int → Int} (hf : P1 (d + 2) f) : ∀ (k : Nat) (v : Int), S n (fun j => f (X * j) * dd k (ω j) v) = 0
  | 0, v => h.mom f hf v
  | k + 1, v => by
    simp only [dd]
    rw [S_ext (G := fun j => f (X * j) * dd k (ω j) (v + 1) - f (X * j) * dd k (ω j) v) fun j => by grind, S_sub, h.mom_dd hf k, h.mom_dd hf k]; rfl
/-- the binomial coefficients in the form are polynomials in the points -/
theorem weight_zero {c : Nat → Int} {U : Nat} (hc : ∀ f, P1 (d + 2) f → S n (fun j => f (X * j) * c j) = 0) (hU : ∀ j, j < n → X * j ≤ U) :
    ∀ (k m : Nat) (P : Int → Int), P1 m P → m + k ≤ d + 2 → S n (fun j => P (X * j) * rr k (U - X * j) * c j) = 0
  | 0, m, P, hP, hm => by
    rw [← hc P (hP.mono (by omega))]
    exact S_ext (fun j => by rw [rr_zero, Int.mul_one]) n
  | k + 1, m, P, hP, hm => by
    have h1 := weight_zero hc hU k (m + 1) _ (hP.lin' (U + k)) (by omega)
    have h2 : ((k : Int) + 1) * S n (fun j => P (X * j) * rr (k + 1) (U - X * j) * c j) = 0 := by
      rw [← h1, ← S_mul]
      apply S_congr; intro j hj
      have h3 := (rr_absorb k).1 (U - X * j)
      have h4 := (rr_absorb k).2 (U - X * j)
      have h5 : ((U - X * j : Nat) : Int) = U - X * j := by rw [Int.natCast_sub (hU j hj)]; push_cast; rfl
      rw [h5] at h3 h4
      grind
    exact (Int.mul_eq_zero.1 h2).resolve_left (by omega)
theorem T_weight {W : Nat → Int} {F : Nat → Nat → Int} (hW : ∀ k, S n (fun l => W l * F l k) = 0) (e : Nat → Int) (m i : Nat) :
    S n (fun l => W l * T m i fun k => e k * F l k) = 0 := by
  rw [S_ext (fun l => (T_mul (W l) (fun k => e k * F l k) m i).symm), S_T]
  exact T_eq_zero fun k _ => by
    rw [S_ext (G := fun l => e k * (W l * F l k)) fun l => by grind, S_mul, hW]; simp
theorem Fam.last (h : Fam n d X ω) {U : Nat} (hU : ∀ j, j < n → X * j ≤ U) : ∀ m i : Nat, i + m ≤ d + 1 →
    S n (fun j => S n fun l => B m i (U - X * j) (U - X * l) (df ω U j) (df ω U l)) = 0
  | 0, i, _ => by
    apply S_eq_zero; intro j _
    apply S_eq_zero; intro l _
    simp [B, Off, T]
  | m + 1, i, hm => by
    have cast : ∀ j, j < n → ((U - X * j : Nat) : Int) = U - X * j := fun j hj => by rw [Int.natCast_sub (hU j hj)]; push_cast; rfl
    -- a linear function of the second point times a binomial coefficient
    have key : ∀ (a b : Int) (k : Nat), S n (fun l => ((a + b * (U - X * l)) * rr i (U - X * l)) * df ω U l k) = 0 := by
      intro a b k
      have h1 : P1 2 fun x => a + b * (U - x) := ⟨a + b * U, fun _ => - b, P1.const _ 0, fun x => by grind⟩
      exact weight_zero (fun f hf => h.mom_dd hf k U) hU i 2 _ h1 (by omega)
    have e : ∀ j l, j < n → l < n → B (m + 1) i (U - X * j) (U - X * l) (df ω U j) (df ω U l)
        = sg i * df ω U j i * (((U - X * j : Int) + (-1) * (U - X * l)) * rr i (U - X * l) * T m (i + 1) (fun k => sg k * rr k (U - X * j) * df ω U l k))
        + sg i * df ω U l i * (((U - X * l : Int) + (-1) * (U - X * j)) * rr i (U - X * j) * T m (i + 1) (fun k => sg k * rr k (U - X * l) * df ω U j k))
        + rr i (U - X * j) * df ω U j i * (((U - X * j + 2 * i : Int) + 1 * (U - X * l)) * rr i (U - X * l) * df ω U l i)
        + B m (i + 1) (U - X * j) (U - X * l) (df ω U j) (df ω U l) := by
      intro j l hj hl
      simp only [B, Off, T]
      rw [cast j hj, cast l hl]
      simp only [ph]
      show _ = sg i * df ω U j i * (((U - X * j : Int) + (-1) * (U - X * l)) * rr i (U - X * l) * T m (i + 1) (ph (U - X * j) (df ω U l)))
        + sg i * df ω U l i * (((U - X * l : Int) + (-1) * (U - X * j)) * rr i (U - X * j) * T m (i + 1) (ph (U - X * l) (df ω U j))) + _ + _
      grind
    rw [S_congr fun j hj => S_congr fun l hl => e j l hj hl]
    have h1 : ∀ j, S n (fun l => sg i * df ω U j i * (((U - X * j : Int) + (-1) * (U - X * l)) * rr i (U - X * l) * T m (i + 1) (fun k => sg k * rr k (U - X * j) * df ω U l k))) = 0 := fun j => by
      rw [S_mul, T_weight (key _ _)]; simp
    have h2 : ∀ l, S n (fun j => sg i * df ω U l i * (((U - X * l : Int) + (-1) * (U - X * j)) * rr i (U - X * j) * T m (i + 1) (fun k => sg k * rr k (U - X * l) * df ω U j k))) = 0 := h1
    have h3 : ∀ j, S n (fun l => rr i (U - X * j) * df ω U j i * (((U - X * j + 2 * i : Int) + 1 * (U - X * l)) * rr i (U - X * l) * df ω U l i)) = 0 := fun j => by
      rw [S_mul, key]; simp
    simp only [S_add]
    rw [S_eq_zero fun j _ => h1 j, S_eq_zero fun j _ => h3 j, h.last hU m (i + 1) (by omega), S_comm, S_eq_zero fun l _ => h2 l]
    rfl

/-! ### The lemma -/
/-- the sum of squares at time `u` -/
def sq (n d X : Nat) (ω : Nat → Int → Int) (u : Nat) : Int := T (d + 1) 0 fun k => ((k : Int) + 1) * (S n (part X ω u k) * S n (part X ω u k))
theorem square_nonneg (k : Nat) (x : Int) : 0 ≤ ((k : Int) + 1) * (x * x) := by
  refine Int.mul_nonneg (by omega) ?_
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
theorem sq_nonneg (u : Nat) : 0 ≤ sq n d X ω u := T_nonneg (fun k => square_nonneg k _) _ _
theorem sum_step (hω : ∀ j, j < n → P1 (d + 1) (ω j)) (hX : 1 ≤ X) (u : Nat) :
    S n (fun j => S n fun l => pot d X ω (u + 1) j l) = S n (fun j => S n fun l => pot d X ω u j l) + 2 * sq n d X ω u := by
  rw [S_congr fun j hj => S_congr fun l hl => pot_step hω hj hl hX u]
  simp only [S_add, S_mul, S_T]
  congr 2
  exact T_congr (fun k => by rw [← S_product, S_ext fun i => S_mul (part X ω u k i) _ n]) _ _
theorem sum_pot (hω : ∀ j, j < n → P1 (d + 1) (ω j)) (hX : 1 ≤ X) : ∀ U : Nat,
    S n (fun j => S n fun l => pot d X ω U j l) = S n (fun j => S n fun l => pot d X ω 0 j l) + 2 * S U (sq n d X ω)
  | 0 => by simp [S]
  | U + 1 => by rw [sum_step hω hX, sum_pot hω hX U, S_succ]; omega
theorem positive (h : Fam n d X ω) (hX : d + 1 ≤ X) (h0 : S n (fun j => S n fun l => term X ω j l) = 0) : ∀ j, j < n → ∀ v, ω j v = 0 := by
  have hX' : 1 ≤ X := by omega
  -- the form at the beginning and at the end
  have h1 : S n (fun j => S n fun l => pot d X ω 0 j l) = 0 := by
    have h2 : S n (fun j => S n fun l => (-1) * term X ω j l) = 0 := by simp only [S_mul, h0]; rfl
    rw [← h2]
    apply S_congr; intro j hj
    apply S_congr; intro l hl
    by_cases e : X * j ≤ 0 ∧ X * l ≤ 0
    · rw [pot_enter h.poly hj hl hX' e.1 e.2 (by omega)]; omega
    · unfold pot; rw [ite_eq_right e]; omega
  have hU : ∀ j, j < n → X * j ≤ X * n := fun j hj => Nat.mul_le_mul_left X (Nat.le_of_lt hj)
  have h2 := sum_pot h.poly hX' (X * n)
  rw [h1, S_congr (G := fun j => S n fun l => B (d + 1) 0 (X * n - X * j) (X * n - X * l) (df ω (X * n : Nat) j) (df ω (X * n : Nat) l)) fun j hj => S_congr fun l hl => by
    unfold pot; rw [ite_eq_left ⟨hU j hj, hU l hl⟩], h.last hU (d + 1) 0 (by omega)] at h2
  -- all squares vanish
  have h3 : ∀ u, u < X * n → sq n d X ω u = 0 := S_nonneg_zero (fun u _ => sq_nonneg u) (by omega)
  have h4 : ∀ u, u < X * n → ∀ k, k ≤ d → S n (part X ω u k) = 0 := fun u hu k hk => by
    have h5 := T_nonneg_zero (fun k => square_nonneg k _) _ _ (h3 u hu) k (by omega) (by omega)
    have h6 := (Int.mul_eq_zero.1 h5).resolve_left (by omega)
    exact (Int.mul_eq_zero.1 h6).elim id id
  -- the partial sums vanish
  have h5 : ∀ u, u < X * n → ∀ e k, k + e = d + 1 → S n (fun j => if X * j ≤ u then df ω u j k * rr k (u - X * j + 1) else 0) = 0 := by
    intro u hu e
    induction e with
    | zero =>
      intro k hk
      apply S_eq_zero; intro j hj
      rw [show df ω u j k = 0 from dd_zero (h.poly j hj) (by omega) _]; simp
    | succ e ih =>
      intro k hk
      have h6 := h4 u hu k (by omega)
      have h7 := ih (k + 1) (by omega)
      have h8 : S n (part X ω u k) = S n (fun j => if X * j ≤ u then df ω u j k * rr k (u - X * j + 1) else 0)
          + S n fun j => if X * j ≤ u then df ω u j (k + 1) * rr (k + 1) (u - X * j + 1) else 0 := by
        rw [← S_add]
        apply S_ext; intro j
        unfold part
        split <;> rfl
      omega
  have h6 : ∀ u, u < X * n → S n (fun j => if X * j ≤ u then ω j u else 0) = 0 := fun u hu => by
    refine Eq.trans (S_ext (fun j => ?_) n) (h5 u hu (d + 1) 0 (by omega))
    simp only [df, dd, rr_zero, Int.mul_one]
  -- one polynomial after the other
  intro j
  induction j using Nat.strongRecOn with
  | _ j ih =>
    intro hj
    refine (h.poly j hj).zeros (fun i => (X * j + i : Nat)) (fun i i' _ _ e => by omega) fun i hi => ?_
    have h7 : X * j + X ≤ X * n := by have := Nat.mul_le_mul_left X (show j + 1 ≤ n from hj); rw [Nat.mul_succ] at this; exact this
    rw [← h6 (X * j + i) (by omega)]
    symm
    rw [S_single_eq hj fun l hl hne => ?_, ite_eq_left (by omega)]
    by_cases h8 : l < j
    · rw [ih l h8 hl]; exact ite_self ..
    · have := Nat.mul_le_mul_left X (show j + 1 ≤ l by omega)
      rw [Nat.mul_succ] at this
      exact ite_eq_right (by omega)
end BookCrossing.Order
