import BookCrossing.Order.Period
/-! # The second linear system

A family in the radical whose polynomials vanish at certain points is zero. -/
namespace BookCrossing.Order

/-! ### Numbers of unknowns -/
/-- the number of the unknown with the indices `tag < Q`, `a`, `b < n`, `i < p`, `j < q` -/
def cd (Q n p q tag a b i j : Nat) : Nat := (((a * n + b) * p + i) * q + j) * Q + tag
theorem pair_ex {A B x : Nat} (h : x < A * B) : ∃ a b, a < A ∧ b < B ∧ x = a * B + b := by
  have hB : 0 < B := Nat.pos_of_ne_zero fun e => by subst e; simp at h
  exact ⟨x / B, x % B, (Nat.div_lt_iff_lt_mul hB).2 h, Nat.mod_lt _ hB, (Nat.div_add_mod' x B).symm⟩
theorem cd_ex {Q m n p q u : Nat} (h : u < m * n * p * q * Q) : ∃ tag a b i j, tag < Q ∧ a < m ∧ b < n ∧ i < p ∧ j < q ∧ u = cd Q n p q tag a b i j := by
  obtain ⟨x, tag, hx, ht, rfl⟩ := pair_ex h
  obtain ⟨y, j, hy, hj, rfl⟩ := pair_ex hx
  obtain ⟨w, i, hw, hi, rfl⟩ := pair_ex hy
  obtain ⟨a, b, ha, hb, rfl⟩ := pair_ex hw
  exact ⟨tag, a, b, i, j, ht, ha, hb, hi, hj, rfl⟩

/-! ### Lists of equations -/
theorem mem_range_flatMap {α : Type} {n : Nat} {f : Nat → List α} {x : α} : x ∈ (List.range n).flatMap f ↔ ∃ i, i < n ∧ x ∈ f i := by
  simp only [List.mem_flatMap, List.mem_range]
theorem length_flatMap_const {α : Type} (f : Nat → List α) (c : Nat) (h : ∀ i, (f i).length = c) : ∀ n, ((List.range n).flatMap f).length = n * c
  | 0 => by simp
  | n + 1 => by rw [List.range_succ, List.flatMap_append, List.length_append, length_flatMap_const f c h n]; simp [h, Nat.succ_mul]

variable {m n p d X : Nat} (K : Circ m n)
/-- the family of polynomials with given coefficients -/
def fam (p d : Nat) (M : Nat → Nat → Nat → Nat → Int) (a b : Nat) : Int → Int → Int := pv p (d + 1) (M a b)
/-- the points after the end of the arc `σ` of the chord `a b` -/
def fA (σ a b k : Nat) : Nat := (K.c (K.en σ a b + 1) + k) % m
def fB (σ a b k : Nat) : Nat := (K.d (K.en σ a b + 1) + k) % n
/-- the points for the arc: first the vertices inside the arc, then the vertices after its end -/
def nA (σ a b k : Nat) : Nat := if k < K.ia σ a b then (K.c (K.st σ a b + 1) + k) % m else fA K σ a b (k - K.ia σ a b)
def nB (σ a b k : Nat) : Nat := if k < K.jb σ a b then (K.d (K.st σ a b + 1) + k) % n else fB K σ a b (k - K.jb σ a b)
theorem nA_eq {σ a b : Nat} (ha : a < m) (hb : b < n) (k : Nat) :
    nA K σ a b k = (K.c (K.st σ a b + 1) + (if k < K.ia σ a b then k else k + (K.c (K.en σ a b + 1) - K.c (K.en σ a b)))) % m := by
  have h1 := K.c_mono (K.st_lt_en (σ := σ) ha hb)
  have h2 := K.c_mono (Nat.le_succ (K.en σ a b))
  unfold nA fA
  by_cases h : k < K.ia σ a b
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]
    unfold Circ.ia at *
    congr 1; simp only [Nat.succ_eq_add_one] at *; omega
theorem nB_eq {σ a b : Nat} (ha : a < m) (hb : b < n) (k : Nat) :
    nB K σ a b k = (K.d (K.st σ a b + 1) + (if k < K.jb σ a b then k else k + (K.d (K.en σ a b + 1) - K.d (K.en σ a b)))) % n := by
  have h1 := K.d_mono (K.st_lt_en (σ := σ) ha hb)
  have h2 := K.d_mono (Nat.le_succ (K.en σ a b))
  unfold nB fB
  by_cases h : k < K.jb σ a b
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]
    unfold Circ.jb at *
    congr 1; simp only [Nat.succ_eq_add_one] at *; omega
theorem Circ.c_succ_le (t : Nat) : K.c (t + 1) ≤ K.c t + 1 := by
  have := K.tot t; have := K.tot (t + 1); have := K.d_mono (Nat.le_succ t)
  simp only [Nat.succ_eq_add_one] at *; omega
theorem Circ.d_succ_le (t : Nat) : K.d (t + 1) ≤ K.d t + 1 := by
  have := K.tot t; have := K.tot (t + 1); have := K.c_mono (Nat.le_succ t)
  simp only [Nat.succ_eq_add_one] at *; omega
theorem nA_inj (hp : p < m) {σ a b : Nat} (ha : a < m) (hb : b < n) (i j : Nat) (hi : i < p) (hj : j < p) (h : (nA K σ a b i : Int) = nA K σ a b j) : i = j := by
  have h1 := K.c_succ_le (K.en σ a b)
  rw [nA_eq K ha hb, nA_eq K ha hb] at h
  have h2 := mod_inj (Int.ofNat_inj.1 h) (by split <;> omega) (by split <;> omega)
  split at h2 <;> split at h2 <;> omega
theorem nB_inj (hn : d + 1 < n) (hX : 1 ≤ X) {σ a b : Nat} (ha : a < m) (hb : b < n) (i j : Nat) (hi : i < d + 1) (hj : j < d + 1) (h : (X : Int) * nB K σ a b i = X * nB K σ a b j) : i = j := by
  have h1 := K.d_succ_le (K.en σ a b)
  rw [nB_eq K ha hb, nB_eq K ha hb] at h
  have h2 := mod_inj (Int.ofNat_inj.1 (Int.eq_of_mul_eq_mul_left (by omega) h)) (by split <;> omega) (by split <;> omega)
  split at h2 <;> split at h2 <;> omega

variable {K}
/-- A polynomial that vanishes at the points of the arc, except for the last ones, vanishes at every chord that crosses the chord `a b`. -/
theorem vanish_inside (hp : p < m) (hn : d + 1 < n) (hX : 1 ≤ X) {σ a b : Nat} (ha : a < m) (hb : b < n) {f : Int → Int → Int} (hf : Q2 p (d + 1) f)
    (h : ∀ k k', k < p → k' < d + 1 → k < K.ia σ a b ∨ k' < K.jb σ a b → f (nA K σ a b k) (X * nB K σ a b k') = 0) :
    (∀ k, k < K.ia σ a b → ∀ v, f (nA K σ a b k) v = 0) ∧ ∀ k', k' < K.jb σ a b → ∀ y, f y (X * nB K σ a b k') = 0 := by
  have iA := nA_inj K hp (σ := σ) ha hb
  have iB := nB_inj (X := X) K hn hX (σ := σ) ha hb
  by_cases h1 : p ≤ K.ia σ a b
  · have h2 := grid hf (α := fun k => nA K σ a b k) (β := fun k => X * nB K σ a b k) iA iB fun k k' hk hk' => h k k' hk hk' (Or.inl (by omega))
    exact ⟨fun _ _ v => h2 _ v, fun _ _ y => h2 y _⟩
  · by_cases h3 : d + 1 ≤ K.jb σ a b
    · have h2 := grid hf (α := fun k => nA K σ a b k) (β := fun k => X * nB K σ a b k) iA iB fun k k' hk hk' => h k k' hk hk' (Or.inr (by omega))
      exact ⟨fun _ _ v => h2 _ v, fun _ _ y => h2 y _⟩
    · exact ⟨fun k hk => (hf.right _).zeros (fun k => X * nB K σ a b k) iB fun k' hk' => h k k' (by omega) hk' (Or.inl hk),
        fun k' hk' => (hf.left _).zeros (fun k => nA K σ a b k) iA fun k hk => h k k' hk (by omega) (Or.inr hk')⟩
theorem vanish_cross (hp : p < m) (hn : d + 1 < n) (hX : 1 ≤ X) {σ a b a' b' : Nat} {f : Int → Int → Int} (hf : Q2 p (d + 1) f)
    (h : ∀ k k', k < p → k' < d + 1 → k < K.ia σ a b ∨ k' < K.jb σ a b → f (nA K σ a b k) (X * nB K σ a b k') = 0)
    (ha : a < m) (hb : b < n) (ha' : a' < m) (hb' : b' < n) (hne : a ≠ a') (hne' : b ≠ b') (hJ : K.J a b a' b' ≠ 0) : f a' (X * b') = 0 := by
  have h1 := vanish_inside hp hn hX ha hb hf h
  rcases K.crossing_inside ha hb ha' hb' hne hne' hJ σ with ⟨k, hk, e⟩ | ⟨k, hk, e⟩
  · have := h1.1 k hk (X * b')
    rwa [show nA K σ a b k = a' by unfold nA; rw [ite_eq_left hk]; exact e] at this
  · have := h1.2 k hk a'
    rwa [show nB K σ a b k = b' by unfold nB; rw [ite_eq_left hk]; exact e] at this
/-- The first vertices after the end of an arc lie inside the other arc of the same chord. -/
theorem other_arc {a b σ k : Nat} (hσ : σ < 2) (ha : a < m) (hb : b < n) (hk : k + K.ia σ a b + 1 < m) : ∃ k', k' < K.ia (1 - σ) a b ∧ nA K (1 - σ) a b k' = fA K σ a b k := by
  have h1 := K.ia_add ha hb
  have h2 := K.c_per (K.pa a + 1)
  have h3 := K.c_per (K.pb b + 1)
  rcases (show σ = 0 ∨ σ = 1 by omega) with rfl | rfl
  · show ∃ k', k' < K.ia 1 a b ∧ nA K 1 a b k' = fA K 0 a b k
    refine ⟨k, by omega, ?_⟩
    unfold nA fA
    rw [ite_eq_left (by omega)]
    unfold Circ.en Circ.st
    simp only [ite_true, Nat.one_ne_zero, ite_false]
    split
    · rfl
    · rw [show K.pb b + (m + n) + 1 = K.pb b + 1 + (m + n) by omega, h3, show K.c (K.pb b + 1) + m + k = K.c (K.pb b + 1) + k + m by omega, Nat.add_mod_right]
  · show ∃ k', k' < K.ia 0 a b ∧ nA K 0 a b k' = fA K 1 a b k
    refine ⟨k, by omega, ?_⟩
    unfold nA fA
    rw [ite_eq_left (by omega)]
    unfold Circ.en Circ.st
    simp only [ite_true, Nat.one_ne_zero, ite_false]
    split
    · rfl
    · rw [show K.pa a + (m + n) + 1 = K.pa a + 1 + (m + n) by omega, h2, show K.c (K.pa a + 1) + m + k = K.c (K.pa a + 1) + k + m by omega, Nat.add_mod_right]
/-- Three polynomials with the sum zero: one for each arc, and one that vanishes at the last points of both arcs. -/
theorem three_zero (hp : p < m) (hn : d + 1 < n) (hX : 1 ≤ X) {a b : Nat} (ha : a < m) (hb : b < n) {r : Nat → Int → Int → Int} {l : Int → Int → Int} (hr : ∀ σ, Q2 p (d + 1) (r σ))
    (h0 : ∀ σ k k', σ < 2 → k < p → k' < d + 1 → k < K.ia σ a b ∨ k' < K.jb σ a b → r σ (nA K σ a b k) (X * nB K σ a b k') = 0)
    (hl : ∀ σ k k', σ < 2 → k < p → k' < d + 1 → K.ia σ a b ≤ k → K.jb σ a b ≤ k' → l (nA K σ a b k) (X * nB K σ a b k') = 0)
    (hs : ∀ y v, r 0 y v + r 1 y v + l y v = 0) : (∀ σ, σ < 2 → ∀ y v, r σ y v = 0) ∧ ∀ y v, l y v = 0 := by
  have h1 : ∀ σ, σ < 2 → ∀ y v, r σ y v = 0 := by
    intro σ hσ
    refine grid (hr σ) (nA_inj K hp (σ := σ) ha hb) (nB_inj (X := X) K hn hX (σ := σ) ha hb) fun k k' hk hk' => ?_
    by_cases h5 : k < K.ia σ a b ∨ k' < K.jb σ a b
    · exact h0 σ k k' hσ hk hk' h5
    · -- here the polynomial of the other arc vanishes
      have h6 := hl σ k k' hσ hk hk' (by omega) (by omega)
      have h7 : r (1 - σ) (nA K σ a b k) (X * nB K σ a b k') = 0 := by
        obtain ⟨k1, h8, h9⟩ := other_arc (K := K) (k := k - K.ia σ a b) hσ ha hb (by omega)
        have h10 := (vanish_inside hp hn hX ha hb (hr (1 - σ)) fun k k' => h0 (1 - σ) k k' (by omega)).1 k1 h8 (X * nB K σ a b k')
        rw [h9] at h10
        rwa [show nA K σ a b k = fA K σ a b (k - K.ia σ a b) by unfold nA; rw [ite_eq_right (by omega)]]
      have h8 := hs (nA K σ a b k) (X * nB K σ a b k')
      rcases (show σ = 0 ∨ σ = 1 by omega) with rfl | rfl
      · rw [Nat.sub_zero] at h7; omega
      · rw [Nat.sub_self] at h7; omega
  exact ⟨h1, fun y v => by have := hs y v; rw [h1 0 (by omega), h1 1 (by omega)] at this; omega⟩

theorem Lin.R {U : (Nat → Int) → Nat → Nat → Int → Int → Int} (h : ∀ a b y v, Lin fun z => U z a b y v) (f : Int → Int → Int) (t : Nat) (y v : Int) : Lin fun z => K.R X (U z) f t y v := by
  unfold Circ.R dA dB
  refine Lin.add (Lin.sum fun a _ => (Lin.sum fun b _ => ((h _ b y v).smul _).smul _).smul _) (Lin.sum fun b _ => ?_)
  have h1 := ((Lin.sum (n := m) fun a _ => ((h a (b % n) y v).smul (f a (X * (b % n : Nat)))).smul (y - a)).smul (v - X * (b % n : Nat))).smul (-1)
  refine ⟨fun z w => ?_, fun c z => ?_⟩
  · have := h1.1 z w; dsimp only at this ⊢; omega
  · have := h1.2 c z; dsimp only at this ⊢; rw [Int.mul_neg]; grind

/-- the family of the second system: a multiple of the given family and one polynomial for every arc -/
def Uz (n p d : Nat) (M : Nat → Nat → Nat → Nat → Int) (N : Nat) (z : Nat → Int) : Nat → Nat → Int → Int → Int :=
  fam p d fun a b i j => z N * M a b i j + (z (cd 2 n p (d + 1) 0 a b i j) + z (cd 2 n p (d + 1) 1 a b i j))
/-- the equations: one for every arc and every point -/
def eq2 (K : Circ m n) (p d X : Nat) (M : Nat → Nat → Nat → Nat → Int) (N σ a b k k' : Nat) (z : Nat → Int) : Int :=
  if k < K.ia σ a b ∨ k' < K.jb σ a b then pv p (d + 1) (fun i j => z (cd 2 n p (d + 1) σ a b i j)) (nA K σ a b k) (X * nB K σ a b k')
  else K.R X (Uz n p d M N z) (arcD K X (K.st σ a b) (K.en σ a b)) (K.en σ a b) (fA K σ a b (k - K.ia σ a b)) (X * fB K σ a b (k' - K.jb σ a b))
    - K.R X (Uz n p d M N z) (arcD K X (K.st σ a b) (K.en σ a b)) (K.pa (fA K σ a b (k - K.ia σ a b))) (fA K σ a b (k - K.ia σ a b)) (X * fB K σ a b (k' - K.jb σ a b))
theorem Uz_eq (n p d : Nat) (M : Nat → Nat → Nat → Nat → Int) (N : Nat) (z : Nat → Int) (a b : Nat) (y v : Int) :
    Uz n p d M N z a b y v = z N * fam p d M a b y v + (pv p (d + 1) (fun i j => z (cd 2 n p (d + 1) 0 a b i j)) y v + pv p (d + 1) (fun i j => z (cd 2 n p (d + 1) 1 a b i j)) y v) := by
  unfold Uz fam
  rw [pv_add p (d + 1) (fun i j => z N * M a b i j) (fun i j => z (cd 2 n p (d + 1) 0 a b i j) + z (cd 2 n p (d + 1) 1 a b i j)), pv_add, pv_smul]
theorem Uz_lin (M : Nat → Nat → Nat → Nat → Int) (N a b : Nat) (y v : Int) : Lin fun z => Uz n p d M N z a b y v :=
  Lin.pv (fun _ _ _ _ => ((Lin.coord N).mul_right _).add ((Lin.coord _).add (Lin.coord _))) y v
theorem Lin.neg {φ : (Nat → Int) → Int} (h : Lin φ) : Lin fun z => - φ z := ⟨fun z w => by dsimp only; rw [h.1]; omega, fun c z => by dsimp only; rw [h.2]; grind⟩
theorem Lin.sub {φ ψ : (Nat → Int) → Int} (h : Lin φ) (k : Lin ψ) : Lin fun z => φ z - ψ z := h.add k.neg
theorem eq2_lin (M : Nat → Nat → Nat → Nat → Int) (N σ a b k k' : Nat) : Lin (eq2 K p d X M N σ a b k k') := by
  unfold eq2
  split
  · exact Lin.pv (fun _ _ _ _ => Lin.coord _) _ _
  · exact (Lin.R (fun a b y v => Uz_lin M N a b y v) _ _ _ _).sub (Lin.R (fun a b y v => Uz_lin M N a b y v) _ _ _ _)

/-- the values of the family at the crossings -/
def Cross0 (K : Circ m n) (X : Nat) (w : Nat → Nat → Int → Int → Int) : Prop :=
  ∀ a b a' b', a < m → b < n → a' < m → b' < n → a ≠ a' → b ≠ b' → K.J a b a' b' ≠ 0 → w a b a' (X * b') * w a' b' a (X * b) = 0
theorem second (hp : p < m) (hn : d + 1 < n) (hX : d + 1 ≤ X) (M : Nat → Nat → Nat → Nat → Int) (hR : Rad K p d X (fam p d M)) (hC : Cross0 K X (fam p d M))
    (hf : ∀ σ a b k k', σ < 2 → a < m → b < n → k < p → k' < d + 1 → K.ia σ a b ≤ k → K.jb σ a b ≤ k' → fam p d M a b (nA K σ a b k) (X * nB K σ a b k') = 0) :
    ∀ a b i j, a < m → b < n → i < p → j < d + 1 → M a b i j = 0 := by
  have hX1 : 1 ≤ X := by omega
  -- a nonzero solution of the system
  obtain ⟨N, hN⟩ : ∃ N, N = m * n * p * (d + 1) * 2 := ⟨_, rfl⟩
  obtain ⟨z, ⟨u, hu, hz⟩, h0⟩ := kernel (N + 1) ((List.range 2).flatMap fun σ => (List.range m).flatMap fun a => (List.range n).flatMap fun b => (List.range p).flatMap fun k =>
      (List.range (d + 1)).map fun k' => eq2 K p d X M N σ a b k k')
    (fun φ hφ => by
      obtain ⟨σ, _, hφ⟩ := mem_range_flatMap.1 hφ
      obtain ⟨a, _, hφ⟩ := mem_range_flatMap.1 hφ
      obtain ⟨b, _, hφ⟩ := mem_range_flatMap.1 hφ
      obtain ⟨k, _, hφ⟩ := mem_range_flatMap.1 hφ
      obtain ⟨k', _, rfl⟩ := List.mem_map.1 hφ
      exact eq2_lin M N σ a b k k')
    (by
      rw [length_flatMap_const _ (m * (n * (p * (d + 1)))) fun σ => length_flatMap_const _ (n * (p * (d + 1))) (fun a => length_flatMap_const _ (p * (d + 1)) (fun b =>
        length_flatMap_const _ (d + 1) (fun k => by simp) _) _) _, hN, Nat.mul_comm 2, ← Nat.mul_assoc, ← Nat.mul_assoc]; omega)
  have h1 : ∀ σ a b k k', σ < 2 → a < m → b < n → k < p → k' < d + 1 → eq2 K p d X M N σ a b k k' z = 0 := fun σ a b k k' h1 h2 h3 h4 h5 =>
    h0 _ (mem_range_flatMap.2 ⟨σ, h1, mem_range_flatMap.2 ⟨a, h2, mem_range_flatMap.2 ⟨b, h3, mem_range_flatMap.2 ⟨k, h4, List.mem_map.2 ⟨k', List.mem_range.2 h5, rfl⟩⟩⟩⟩⟩)
  obtain ⟨r, hr⟩ : ∃ r : Nat → Nat → Nat → Int → Int → Int, r = fun σ a b => pv p (d + 1) fun i j => z (cd 2 n p (d + 1) σ a b i j) := ⟨_, rfl⟩
  have rQ : ∀ σ a b, Q2 p (d + 1) (r σ a b) := fun σ a b => by rw [hr]; exact pv_poly _ _ _
  have r0 : ∀ σ a b, σ < 2 → a < m → b < n → ∀ k k', k < p → k' < d + 1 → k < K.ia σ a b ∨ k' < K.jb σ a b → r σ a b (nA K σ a b k) (X * nB K σ a b k') = 0 := by
    intro σ a b hσ ha hb k k' hk hk' h2
    have h3 := h1 σ a b k k' hσ ha hb hk hk'
    unfold eq2 at h3
    rw [ite_eq_left h2] at h3
    rw [hr]; exact h3
  have rC : ∀ σ a b a' b', σ < 2 → a < m → b < n → a' < m → b' < n → a ≠ a' → b ≠ b' → K.J a b a' b' ≠ 0 → r σ a b a' (X * b') = 0 := fun σ a b a' b' hσ ha hb ha' hb' h3 h4 h5 =>
    vanish_cross hp hn hX1 (rQ σ a b) (r0 σ a b hσ ha hb) ha hb ha' hb' h3 h4 h5
  -- the family of the solution
  obtain ⟨w, hw⟩ : ∃ w, w = Uz n p d M N z := ⟨_, rfl⟩
  have wE : ∀ a b y v, w a b y v = z N * fam p d M a b y v + (r 0 a b y v + r 1 a b y v) := fun a b y v => by rw [hw, Uz_eq, hr]
  have wF : Fpoly m n p d w := fun a b _ _ => by rw [hw]; exact pv_poly _ _ _
  have wR : Rad K p d X w := by
    intro h hh a' b' ha' hb'
    have h3 := hR h hh a' b' ha' hb'
    have h4 : S m (fun a => S n fun b => z N * (K.J a b a' b' * ((((a : Int) - a') * ((X : Int) * b - X * b')) * (fam p d M a b a' (X * b') * h a (X * b))))) = 0 := by
      simp only [S_mul]; rw [h3]; simp
    rw [← h4]
    apply S_congr; intro a ha
    apply S_congr; intro b hb
    rw [wE]
    by_cases e1 : a = a'
    · subst e1; simp
    · by_cases e2 : b = b'
      · subst e2; simp
      · by_cases e3 : K.J a b a' b' = 0
        · rw [e3]; simp
        · rw [rC 0 a b a' b' (by omega) ha hb ha' hb' e1 e2 e3, rC 1 a b a' b' (by omega) ha hb ha' hb' e1 e2 e3]; grind
  have wA : AllArcs K p d X w := by
    refine allArcs (by omega) (by omega) fun σ a b hσ ha hb hi hj k k' hk hk' => ?_
    have h3 := h1 σ a b (K.ia σ a b + k) (K.jb σ a b + k') hσ ha hb (by unfold Circ.ia at *; omega) (by unfold Circ.jb at *; omega)
    unfold eq2 at h3
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, ← hw] at h3
    exact Int.sub_eq_zero.1 h3
  have wZ := radical wF wR hp hn hX1 wA
  have w0 := descent K hX p w wZ fun a b a' b' ha hb ha' hb' h3 h4 h5 => by
    have h6 := hC a b a' b' ha hb ha' hb' h3 h4 h5
    have h7 : K.J a' b' a b ≠ 0 := by rw [K.J_symm]; omega
    rw [wE, wE, rC 0 a b a' b' (by omega) ha hb ha' hb' h3 h4 h5, rC 1 a b a' b' (by omega) ha hb ha' hb' h3 h4 h5,
      rC 0 a' b' a b (by omega) ha' hb' ha hb h3.symm h4.symm h7, rC 1 a' b' a b (by omega) ha' hb' ha hb h3.symm h4.symm h7]
    grind
  -- the polynomials of the arcs vanish
  have key : ∀ a b, a < m → b < n → (∀ σ, σ < 2 → ∀ y v, r σ a b y v = 0) ∧ ∀ y v, z N * fam p d M a b y v = 0 := fun a b ha hb =>
    three_zero (K := K) hp hn hX1 ha hb (r := fun σ => r σ a b) (l := fun y v => z N * fam p d M a b y v) (fun σ => rQ σ a b) (fun σ k k' hσ => r0 σ a b hσ ha hb k k')
      (fun σ k k' hσ hk hk' h1 h2 => by rw [hf σ a b k k' hσ ha hb hk hk' h1 h2]; simp) fun y v => by have := w0 a b ha hb y v; rw [wE] at this; omega
  by_cases hc : z N = 0
  · -- then the solution is zero
    exfalso
    by_cases e : u = N
    · subst e; exact hz hc
    · obtain ⟨σ, a, b, i, j, hσ, ha, hb, hi, hj, rfl⟩ := cd_ex (Q := 2) (m := m) (n := n) (p := p) (q := d + 1) (u := u) (by omega)
      apply hz
      have h5 := (key a b ha hb).1 σ hσ
      rw [hr] at h5
      exact pv_inj h5 i j hi hj
  · intro a b i j ha hb hi hj
    exact pv_inj (fun y v => (Int.mul_eq_zero.1 ((key a b ha hb).2 y v)).resolve_left hc) i j hi hj
end BookCrossing.Order
