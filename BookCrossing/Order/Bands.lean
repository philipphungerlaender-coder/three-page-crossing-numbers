import BookCrossing.Order.Rotation
/-! # A drawing for every order of the vertices with a rotational symmetry

The page of the edge between an a-vertex and the b-vertex with the number `b` is the quotient of `g + b + κ` by `q` modulo `k`, where `g` is the number of b-vertices before the a-vertex. We count the crossings of this drawing. -/
namespace BookCrossing.Order
open BookCrossing
variable {m n k p q : Nat}

theorem S_rev (F : Nat → Int) : ∀ n, S n (fun i => F (n - 1 - i)) = S n F
  | 0 => rfl
  | n + 1 => by
    rw [S_succ', S_succ, ← S_rev F n, S_ext (F := fun i => F (n + 1 - 1 - (i + 1))) (G := fun i => F (n - 1 - i)) fun i => by rw [show n + 1 - 1 - (i + 1) = n - 1 - i by omega]]
    rw [show n + 1 - 1 - 0 = n by omega]; omega

/-! ### Pairs in one block -/
/-- the number of pairs of numbers below `q` whose difference is larger than `δ` -/
def far (q δ : Nat) : Int := S q fun x => S q fun x' => if x + δ < x' then 1 else 0
theorem far_eq {q δ : Nat} (h : δ ≤ q) : 2 * far q δ = (q - δ) * (q - δ - 1) := by
  obtain ⟨l, rfl⟩ : ∃ l, q = l + δ := ⟨q - δ, by omega⟩
  unfold far
  rw [S_ext (G := fun x => ((l - (x + 1) : Nat) : Int)) fun x => by
    have h1 := S_count (x + δ + 1) (l + δ) (l + δ)
    rw [S_congr (G := fun x' => if x + δ < x' then 1 else 0) fun x' hx' => by split <;> split <;> omega] at h1
    rw [h1]; omega, S_short (l := l) (by omega) fun i hi => by omega, S_congr (G := fun x => ((l : Int) - x) - 1) fun x hx => by omega, S_sub, S_const, Int.mul_sub, S_down]
  push_cast; grind
/-- the block that is divided into two parts by the start of the circle -/
theorem far_block (ρ e δ : Nat) (c : Int) :
    S (ρ + e) (fun x => S (ρ + e) fun x' => if ρ ≤ x ∧ x' < ρ then c + (if x + δ < ρ + e + x' then 1 else 0) else if x < ρ ∧ ρ ≤ x' then 0 else if x + δ < x' then 1 else 0) = far (ρ + e) δ + c * (ρ * e) := by
  unfold far
  simp only [S_append, S_add]
  rw [S_congr (n := ρ) (G := fun x => S ρ fun x' => if x + δ < x' then 1 else 0) fun x hx => S_congr fun x' hx' => by rw [ite_eq_right (by omega), ite_eq_right (by omega)],
    S_zero2 (m := ρ) (n := e) (F := fun x i => if ρ ≤ x ∧ ρ + i < ρ then c + (if x + δ < ρ + e + (ρ + i) then 1 else 0) else if x < ρ ∧ ρ ≤ ρ + i then 0 else if x + δ < ρ + i then 1 else 0) fun x i hx _ => by rw [ite_eq_right (by omega), ite_eq_left (by omega)],
    S_congr (n := e) (G := fun x => S ρ fun x' => c + if ρ + x + δ < ρ + e + x' then 1 else 0) fun x _ => S_congr fun x' hx' => by rw [ite_eq_left (by omega)],
    S_congr (n := e) (G := fun x => S e fun x' => if ρ + x + δ < ρ + x' then 1 else 0) fun x _ => S_congr fun x' _ => by rw [ite_eq_right (by omega), ite_eq_right (by omega)],
    S_zero2 (m := e) (n := ρ) (F := fun x x' => if ρ + x + δ < x' then 1 else 0) fun x x' _ hx' => ite_eq_right (by omega)]
  -- both parts of the block change their places
  have h1 : S e (fun x => S ρ fun x' => if ρ + x + δ < ρ + e + x' then 1 else 0) = S ρ fun x => S e fun x' => if x + δ < ρ + x' then 1 else 0 := by
    rw [S_comm (fun x x' => if x + δ < ρ + x' then 1 else 0), ← S_rev (fun x => S ρ fun x' => if x' + δ < ρ + x then 1 else 0)]
    apply S_congr; intro x hx
    rw [← S_rev (fun x' => if x' + δ < ρ + (e - 1 - x) then 1 else 0)]
    apply S_congr; intro x' hx'
    split <;> split <;> omega
  rw [S_ext (F := fun x => S ρ fun x' => c + if ρ + x + δ < ρ + e + x' then 1 else 0) fun x => S_add _ _ _, S_add, h1]
  simp only [S_const]
  grind
/-! ### Pairs on one page -/
/-- the block of a number: `k` blocks of `q` consecutive numbers follow each other again and again -/
def blk (k q z : Nat) : Nat := z / q % k
theorem blk_eq {t j x : Nat} (hx : x < q) : blk k q (q * t + (q * j + x)) = (t + j) % k := by
  unfold blk
  rw [show q * t + (q * j + x) = x + q * (t + j) by rw [Nat.mul_add]; omega, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hx, Nat.zero_add]
theorem blk_per (hq : 0 < q) (z s : Nat) : blk k q (z + k * q * s) = blk k q z := by
  unfold blk
  rw [show z + k * q * s = z + q * (k * s) by rw [Nat.mul_comm k q, Nat.mul_assoc], Nat.add_mul_div_left _ _ hq, Nat.add_mul_mod_self_left]
theorem add_mod_inj {t j j' : Nat} (hj : j < k) (hj' : j' < k) (h : (t + j) % k = (t + j') % k) : j = j' := by
  have h1 := Nat.div_add_mod (t + j) k
  have h2 := Nat.div_add_mod (t + j') k
  rcases Nat.lt_trichotomy ((t + j) / k) ((t + j') / k) with h3 | h3 | h3
  · have := Nat.mul_le_mul_left k (show (t + j) / k + 1 ≤ (t + j') / k from h3)
    rw [Nat.mul_succ] at this; omega
  · rw [h3] at h1; omega
  · have := Nat.mul_le_mul_left k (show (t + j') / k + 1 ≤ (t + j) / k from h3)
    rw [Nat.mul_succ] at this; omega
/-- a sum over all pairs in one block -/
theorem S_blk (ω : Nat) (hq : 0 < q) (G : Nat → Nat → Int) : S (k * q) (fun μ => S (k * q) fun μ' => if blk k q (ω + μ) = blk k q (ω + μ') then G μ μ' else 0)
    = S k fun j => S q fun x => S q fun x' => G (cyc (ω % q) (k * q) (q * j + x)) (cyc (ω % q) (k * q) (q * j + x')) := by
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · subst h0; rw [Nat.zero_mul]; rfl
  have hρ := Nat.mod_lt ω hq
  have hle : ω % q ≤ k * q := Nat.le_trans (Nat.le_of_lt hρ) (Nat.le_mul_of_pos_left _ h0)
  have hb : ∀ j x, j < k → x < q → blk k q (ω + cyc (ω % q) (k * q) (q * j + x)) = (ω / q + j) % k := fun j x hj hx => by
    have h1 := Nat.div_add_mod ω q
    rw [← blk_eq hx]
    unfold cyc
    split
    · congr 1; omega
    · exact (congrArg (blk k q) (by omega)).trans (blk_per hq (q * (ω / q) + (q * j + x)) 1)
  rw [← S_rot hle fun μ => S (k * q) fun μ' => if blk k q (ω + μ) = blk k q (ω + μ') then G μ μ' else 0, S_mul_add]
  apply S_congr; intro j hj
  apply S_congr; intro x hx
  show S (k * q) (fun μ' => if blk k q (ω + cyc (ω % q) (k * q) (q * j + x)) = blk k q (ω + μ') then G (cyc (ω % q) (k * q) (q * j + x)) μ' else 0) = _
  rw [← S_rot hle fun μ' => if blk k q (ω + cyc (ω % q) (k * q) (q * j + x)) = blk k q (ω + μ') then G (cyc (ω % q) (k * q) (q * j + x)) μ' else 0, S_mul_add,
    S_single_eq hj fun j' hj' hne => S_eq_zero fun x' hx' => ?_]
  · apply S_congr; intro x' hx'
    exact ite_eq_left ((hb j x hj hx).trans (hb j x' hj hx').symm)
  · exact ite_eq_right fun h => hne (add_mod_inj hj' hj ((hb j' x' hj' hx').symm.trans (h.symm.trans (hb j x hj hx))))

def psi (q z : Nat) : Int := ((z % q : Nat) : Int) * (q - (z % q : Nat))
theorem S_blk_far {δ : Nat} {c : Int} (ω : Nat) (hk : 0 < k) (hq : 0 < q) (G : Nat → Nat → Int) (h1 : ∀ u v, v < u + q → G u v = if u + δ < v then 1 else 0)
    (h2 : ∀ x x', x' < ω % q → ω % q ≤ x → x < q → G (x - ω % q) (x' + k * q - ω % q) = c + if x + δ < q + x' then 1 else 0) :
    S (k * q) (fun μ => S (k * q) fun μ' => if blk k q (ω + μ) = blk k q (ω + μ') then G μ μ' else 0) = k * far q δ + c * psi q ω := by
  have hρ := Nat.mod_lt ω hq
  rw [S_blk ω hq G]
  unfold psi cyc
  generalize ω % q = ρ at *
  obtain ⟨e, rfl⟩ : ∃ e, q = ρ + e := ⟨q - ρ, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hn : ρ + e ≤ (k + 1) * (ρ + e) := Nat.le_mul_of_pos_left _ (by omega)
  have h3 := far_block ρ e δ c
  rw [S_succ', S_ext (F := fun j => S (ρ + e) fun x => S (ρ + e) fun x' => G (if ρ ≤ (ρ + e) * (j + 1) + x then (ρ + e) * (j + 1) + x - ρ else (ρ + e) * (j + 1) + x + (k + 1) * (ρ + e) - ρ)
      (if ρ ≤ (ρ + e) * (j + 1) + x' then (ρ + e) * (j + 1) + x' - ρ else (ρ + e) * (j + 1) + x' + (k + 1) * (ρ + e) - ρ)) (G := fun _ => far (ρ + e) δ) fun j => S_congr fun x hx => S_congr fun x' hx' => by
    rw [Nat.mul_succ, ite_eq_left (by omega), ite_eq_left (by omega), h1 _ _ (by omega)]
    split <;> split <;> omega, S_const,
    S_congr (n := ρ + e) (G := fun x => S (ρ + e) fun x' => if ρ ≤ x ∧ x' < ρ then c + (if x + δ < ρ + e + x' then 1 else 0) else if x < ρ ∧ ρ ≤ x' then 0 else if x + δ < x' then 1 else 0) fun x hx => S_congr fun x' hx' => by
      rw [Nat.mul_zero, Nat.zero_add, Nat.zero_add]
      by_cases a1 : ρ ≤ x <;> by_cases a2 : ρ ≤ x'
      · rw [ite_eq_left a1, ite_eq_left a2, h1 _ _ (by omega), ite_eq_right (c := ρ ≤ x ∧ x' < ρ) (by omega), ite_eq_right (c := x < ρ ∧ ρ ≤ x') (by omega)]
        split <;> split <;> omega
      · rw [ite_eq_left a1, ite_eq_right a2, h2 x x' (by omega) a1 hx, ite_eq_left (c := ρ ≤ x ∧ x' < ρ) (by omega)]
      · rw [ite_eq_right a1, ite_eq_left a2, h1 _ _ (by omega), ite_eq_right (c := ρ ≤ x ∧ x' < ρ) (by omega), ite_eq_left (c := x < ρ ∧ ρ ≤ x') (by omega)]
        exact ite_eq_right (by omega)
      · rw [ite_eq_right a1, ite_eq_right a2, h1 _ _ (by omega), ite_eq_right (c := ρ ≤ x ∧ x' < ρ) (by omega), ite_eq_right (c := x < ρ ∧ ρ ≤ x') (by omega)]
        split <;> split <;> omega, h3]
  push_cast; grind

/-- the number of pairs `μ, μ'` in one block with `μ + δ < μ'` -/
def near (k q δ ω : Nat) : Int := S (k * q) fun μ => S (k * q) fun μ' => if blk k q (ω + μ) = blk k q (ω + μ') then (if μ + δ < μ' then 1 else 0) else 0
theorem near_zero (ω : Nat) (hk : 0 < k) (hq : 0 < q) : near k q 0 ω = k * far q 0 := by
  have h1 := S_blk_far (δ := 0) (c := 0) ω hk hq (fun μ μ' => if μ + 0 < μ' then 1 else 0) (fun _ _ _ => rfl) fun x x' h1 h2 h3 => by
    have : q ≤ k * q := Nat.le_mul_of_pos_left _ hk
    rw [ite_eq_left (by omega), ite_eq_left (by omega)]; rfl
  exact h1.trans (by grind)
theorem near_sum {δ : Nat} (ω : Nat) (hk : 0 < k) (hq : 0 < q) (hδ : δ ≤ q) : S k (fun s => near k q (δ + q * s) ω) = k * far q δ + (k - 1) * psi q ω := by
  unfold near
  rw [S_comm (fun s μ => S (k * q) fun μ' => if blk k q (ω + μ) = blk k q (ω + μ') then (if μ + (δ + q * s) < μ' then 1 else 0) else 0)]
  rw [← S_blk_far (δ := δ) (c := k - 1) ω hk hq (fun μ μ' => S k fun s => if μ + (δ + q * s) < μ' then 1 else 0) ?_ ?_]
  · apply S_ext; intro μ
    rw [S_comm]
    apply S_ext; intro μ'
    split
    · rfl
    · exact S_zero _
  · intro u v huv
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [S_succ', S_eq_zero fun s _ => ite_eq_right (by rw [Nat.mul_succ]; omega), Int.add_zero]; rfl
  · intro x x' h1 h2 h3
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [Nat.succ_mul, Nat.mul_comm k q, S_succ, S_congr (G := fun _ => 1) fun s hs => ite_eq_left (by have := Nat.mul_le_mul_left q (show s + 1 ≤ k from hs); rw [Nat.mul_succ] at this; omega), S_const]
    push_cast
    split <;> split <;> omega

/-! ### The crossings of two edges in the order of their four ends -/
/-- The a-vertex `a`, the a-vertex `a'`, the b-vertex `b` and the b-vertex `b'` follow each other in this order on the circle. -/
def Cy (K : Circ m n) (a b a' b' : Nat) : Prop := cyc (K.da a') n b + gap K a a' < cyc (K.da a) n b'
instance (K : Circ m n) (a b a' b' : Nat) : Decidable (Cy K a b a' b') := by unfold Cy; infer_instance
theorem cy_J (K : Circ m n) {a b a' b' : Nat} (ha : a < m) (hb : b < n) (ha' : a' < m) (hb' : b' < n) (hne : a ≠ a') :
    (Cy K a b a' b' ∧ ¬ Cy K a' b' a b ∧ b ≠ b' ∧ K.J a b a' b' ≠ 0) ∨ (¬ Cy K a b a' b' ∧ Cy K a' b' a b ∧ b ≠ b' ∧ K.J a b a' b' ≠ 0) ∨
      (¬ Cy K a b a' b' ∧ ¬ Cy K a' b' a b ∧ (b ≠ b' → K.J a b a' b' = 0)) := by
  have d1 : K.da a ≤ n := Circ.d_le (Nat.le_of_lt (K.pa_bound ha))
  have d2 : K.da a' ≤ n := Circ.d_le (Nat.le_of_lt (K.pa_bound ha'))
  have l1 : K.pb b < K.pa a ↔ b < K.da a := K.pb_lt
  have l2 : K.pb b < K.pa a' ↔ b < K.da a' := K.pb_lt
  have l3 : K.pb b' < K.pa a ↔ b' < K.da a := K.pb_lt
  have l4 : K.pb b' < K.pa a' ↔ b' < K.da a' := K.pb_lt
  have k1 := K.pa_ne_pb a b
  have k2 := K.pa_ne_pb a' b
  have k3 := K.pa_ne_pb a b'
  have k4 := K.pa_ne_pb a' b'
  have m5 := K.da_mono (a := a) (a' := a')
  have m6 := K.da_mono (a := a') (a' := a)
  have hJ : K.J a b a' b' = tt a a' - (if b' < K.da a then -1 else 1) - (if b < K.da a' then 1 else -1) + tt b b' := by
    unfold Circ.J
    rw [K.tt_pa, K.tt_pb]
    congr 2
    · congr 1; unfold tt; split <;> split <;> omega
    · unfold tt; split <;> split <;> omega
  rw [hJ]
  unfold Cy cyc gap tt
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have m7 := m5 (Nat.le_of_lt h)
    rw [ite_eq_left (Nat.le_of_lt h), ite_eq_right (c := a' ≤ a) (by omega)]
    repeat' split
    all_goals omega
  · have m7 := m6 (Nat.le_of_lt h)
    rw [ite_eq_right (c := a ≤ a') (by omega), ite_eq_left (Nat.le_of_lt h)]
    repeat' split
    all_goals omega

/-- the number of crossings as a sum over all pairs of edges `a b` and `a' b'` for which the four ends follow each other in the order `a, a', b, b'` -/
theorem crk_cy (K : Circ m n) (pg : Nat → Nat → Nat) :
    crk K pg = S m fun a => S m fun a' => S n fun b => S n fun b' => if a ≠ a' ∧ pg a b = pg a' b' ∧ Cy K a b a' b' then 1 else 0 := by
  obtain ⟨X, hX⟩ : ∃ X : Nat → Nat → Nat → Nat → Int, X = fun b b' a a' => if a ≠ a' ∧ pg a b = pg a' b' ∧ Cy K a b a' b' then 1 else 0 := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : Nat → Nat → Int, U = fun b b' => S m fun a => S m fun a' => X b b' a a' := ⟨_, rfl⟩
  have h1 : crk K pg = S n fun b => S n fun b' => if b < b' then U b b' + U b' b else 0 := by
    unfold crk
    apply S_congr; intro b hb
    apply S_congr; intro b' hb'
    by_cases h : b < b'
    · rw [ite_eq_left h, hU]; dsimp only
      rw [S_comm (fun a a' => X b' b a a'), ← S_add2]
      apply S_congr; intro a ha
      apply S_congr; intro a' ha'
      rw [hX]; dsimp only
      by_cases h2 : a ≠ a' ∧ pg a b = pg a' b'
      · have h3 := cy_J K ha hb ha' hb' h2.1
        rcases h3 with ⟨c1, c2, _, c3⟩ | ⟨c1, c2, _, c3⟩ | ⟨c1, c2, c3⟩
        · rw [ite_eq_left ⟨h, h2.2, h2.1, c3⟩, ite_eq_left ⟨h2.1, h2.2, c1⟩, ite_eq_right fun h4 => c2 h4.2.2]; rfl
        · rw [ite_eq_left ⟨h, h2.2, h2.1, c3⟩, ite_eq_right fun h4 => c1 h4.2.2, ite_eq_left ⟨h2.1.symm, h2.2.symm, c2⟩]; rfl
        · rw [ite_eq_right fun h4 => h4.2.2.2 (c3 (by omega)), ite_eq_right fun h4 => c1 h4.2.2, ite_eq_right fun h4 => c2 h4.2.2]; rfl
      · rw [ite_eq_right fun h4 => h2 ⟨h4.2.2.1, h4.2.1⟩, ite_eq_right fun h4 => h2 ⟨h4.1, h4.2.1⟩, ite_eq_right fun h4 => h2 ⟨h4.1.symm, h4.2.1.symm⟩]; rfl
    · rw [ite_eq_right h]
      exact S_zero2 fun a a' _ _ => ite_eq_right fun h2 => h h2.1
  have h2 := half_sum (fun b b' => if b = b' then 0 else U b b' + U b' b) n (fun b b' _ _ => by
    by_cases h : b = b'
    · subst h; rfl
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]; omega) fun b _ => ite_eq_left rfl
  have h3 : ∀ b, b < n → U b b = 0 := fun b hb => by
    rw [hU]; dsimp only
    refine S_zero2 fun a a' ha ha' => ?_
    rw [hX]
    refine ite_eq_right fun h => ?_
    rcases cy_J K ha hb ha' hb h.1 with ⟨_, _, c, _⟩ | ⟨_, _, c, _⟩ | ⟨c, _⟩
    · exact c rfl
    · exact c rfl
    · exact c h.2.2
  have h4 : S n (fun b => S n fun b' => if b = b' then 0 else U b b' + U b' b) = 2 * S n fun b => S n fun b' => U b b' := by
    rw [S_congr (G := fun b => (S n fun b' => U b b') + S n fun b' => U b' b) fun b hb => by
      rw [← S_add]
      apply S_congr; intro b' _
      by_cases h : b = b'
      · subst h; rw [ite_eq_left rfl, h3 b hb]; rfl
      · rw [ite_eq_right h], S_add, S_comm (fun b b' => U b' b)]; omega
  have h5 : (S n fun b => S n fun b' => if b < b' then (if b = b' then 0 else U b b' + U b' b) else 0) = S n fun b => S n fun b' => if b < b' then U b b' + U b' b else 0 :=
    S_ext (fun b => S_ext (fun b' => by
      by_cases h : b < b'
      · rw [ite_eq_left h, ite_eq_left h, ite_eq_right (by omega)]
      · rw [ite_eq_right h, ite_eq_right h]) n) n
  have h6 : crk K pg = S n fun b => S n fun b' => U b b' := by rw [h1]; omega
  rw [h6, hU, hX]
  exact S_swap4 _ _ _ _ _
end BookCrossing.Order
