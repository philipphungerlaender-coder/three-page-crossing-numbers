import BookCrossing.Order.Page
/-! # The inequality for one page -/
namespace BookCrossing.Order
variable {m n p d X : Nat}

theorem mul_self_nonneg' (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
theorem squares_zero {F : Nat → Nat → Nat → Nat → Int} {m n p q : Nat} (h : S m (fun a => S n fun b => S p fun i => S q fun j => F a b i j * F a b i j) = 0)
    (a b i j : Nat) (ha : a < m) (hb : b < n) (hi : i < p) (hj : j < q) : F a b i j = 0 := by
  have h1 := S_nonneg_zero (fun a _ => S_nonneg fun b _ => S_nonneg fun i _ => S_nonneg fun j _ => mul_self_nonneg' (F a b i j)) h a ha
  have h2 := S_nonneg_zero (fun b _ => S_nonneg fun i _ => S_nonneg fun j _ => mul_self_nonneg' (F a b i j)) h1 b hb
  have h3 := S_nonneg_zero (fun i _ => S_nonneg fun j _ => mul_self_nonneg' (F a b i j)) h2 i hi
  have h4 := S_nonneg_zero (fun j _ => mul_self_nonneg' (F a b i j)) h3 j hj
  exact (Int.mul_eq_zero.1 h4).elim id id

theorem Lin.co (tag a b i j : Nat) : Lin fun z => co n p d z tag a b i j := Lin.coord _
theorem Lin.fam (tag a b : Nat) (y v : Int) : Lin fun z => fam p d (Order.co n p d z tag) a b y v := Lin.pv (fun _ _ _ _ => Lin.co _ _ _ _ _) y v
theorem Lin.dual (K : Circ m n) (a b i j : Nat) : Lin fun z => dual K p d X (Order.co n p d z 3) a b i j := by
  unfold Order.dual
  exact Lin.sum fun a1 _ => Lin.sum fun b1 _ => (((Lin.fam 3 a1 b1 _ _).mul_right _).smul _).smul _
theorem Lin.tot0 (K : Circ m n) (a b i j : Nat) : Lin fun z => tot0 K p d X z a b i j :=
  (((Lin.co _ _ _ _ _).add (Lin.co _ _ _ _ _)).add (Lin.co _ _ _ _ _)).add (Lin.dual K a b i j)
theorem lin_all (K : Circ m n) (G : Nat → Nat → Bool) (φ : (Nat → Int) → Int) (h : φ ∈ E1 K p d X G ++ E2 m n p d G ++ E3 K p d X ++ E4 K p d X G) : Lin φ := by
  simp only [List.mem_append] at h
  rcases h with ((h | h) | h) | h
  · obtain ⟨σ, _, h⟩ := mem_range_flatMap.1 h
    obtain ⟨a, _, h⟩ := mem_range_flatMap.1 h
    obtain ⟨b, _, h⟩ := mem_range_flatMap.1 h
    obtain ⟨k, _, h⟩ := mem_range_flatMap.1 h
    obtain ⟨k', _, h⟩ := mem_range_flatMap.1 h
    split at h
    · rw [List.mem_singleton.1 h]; exact Lin.fam _ _ _ _ _
    · split at h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl <;> exact Lin.fam _ _ _ _ _
      · simp at h
  · obtain ⟨a, _, h⟩ := mem_range_flatMap.1 h
    obtain ⟨b, _, h⟩ := mem_range_flatMap.1 h
    split at h
    · simp at h
    · obtain ⟨i, _, h⟩ := mem_range_flatMap.1 h
      obtain ⟨j, _, h⟩ := mem_range_flatMap.1 h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> exact Lin.co _ _ _ _ _
  · obtain ⟨i, _, h⟩ := mem_range_flatMap.1 h
    obtain ⟨j, _, h⟩ := mem_range_flatMap.1 h
    rcases List.mem_append.1 h with h | h
    · obtain ⟨a, _, h⟩ := mem_range_flatMap.1 h
      obtain ⟨e, _, rfl⟩ := List.mem_map.1 h
      exact Lin.sum fun b _ => (Lin.tot0 K a b i j).smul _
    · obtain ⟨b, _, h⟩ := mem_range_flatMap.1 h
      obtain ⟨e, _, rfl⟩ := List.mem_map.1 h
      exact Lin.sum fun a _ => (Lin.tot0 K a _ i j).smul _
  · obtain ⟨b, _, h⟩ := mem_range_flatMap.1 h
    obtain ⟨b', _, h⟩ := mem_range_flatMap.1 h
    obtain ⟨a, _, h⟩ := mem_range_flatMap.1 h
    obtain ⟨a', _, h⟩ := mem_range_flatMap.1 h
    split at h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> exact Lin.fam _ _ _ _ _
    · simp at h

/-- The number of crossings on one page, for every order of the vertices on the circle and every set `G` of chords. -/
theorem one_page (K : Circ m n) (hp : p < m) (hn : d + 1 < n) (G : Nat → Nat → Bool) :
    2 * (p * (d + 1)) * edges m n G + Phi K p d ≤ 2 * crs K G + p * (d + 1) * (m * (d + 2) + (n - (d + 2)) * (p + 1)) + 2 * PhiOn K p d G := by
  refine Classical.byContradiction fun hneg => ?_
  obtain ⟨X, hX⟩ : ∃ X, X = d + 1 := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := by omega
  obtain ⟨z, ⟨u, hu, hz⟩, h0⟩ := kernel (m * n * p * (d + 1) * 4) (E1 K p d X G ++ E2 m n p d G ++ E3 K p d X ++ E4 K p d X G) (lin_all K G) (by
    have h1 := length_E1 (X := X) (p := p) (d := d) K G
    have h2 := length_E2 (m := m) (n := n) (p := p) (d := d) G
    have h3 := length_E3 (X := X) (p := p) (d := d) K (by omega)
    have h4 := length_E4 (X := X) (p := p) (d := d) K G
    simp only [List.length_append]
    have h5 : (((m * n * p * (d + 1) * 4 : Nat)) : Int) = 4 * (m * n * (p * (d + 1))) := by push_cast; grind
    omega)
  -- the equations
  have e1 : ∀ σ a b k k', σ < 2 → a < m → b < n → k < p → k' < d + 1 → ∀ φ, φ ∈ (if k < K.ia σ a b ∨ k' < K.jb σ a b then [at' K p d X σ σ a b k k'] else
      if G a b then [at' K p d X 2 σ a b k k', at' K p d X 3 σ a b k k'] else [] : List ((Nat → Int) → Int)) → φ z = 0 := fun σ a b k k' h1 h2 h3 h4 h5 φ hφ =>
    h0 _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (mem_range_flatMap.2 ⟨σ, h1, mem_range_flatMap.2 ⟨a, h2, mem_range_flatMap.2 ⟨b, h3, mem_range_flatMap.2 ⟨k, h4, mem_range_flatMap.2 ⟨k', h5, hφ⟩⟩⟩⟩⟩))))
  have e2 : ∀ a b, a < m → b < n → G a b = false → ∀ i j, i < p → j < d + 1 → co n p d z 2 a b i j = 0 ∧ co n p d z 3 a b i j = 0 := fun a b h1 h2 h3 i j hi hj => by
    have h4 : ∀ φ, φ ∈ [fun z => co n p d z 2 a b i j, fun z => co n p d z 3 a b i j] → φ z = 0 := fun φ hφ =>
      h0 _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (mem_range_flatMap.2 ⟨a, h1, mem_range_flatMap.2 ⟨b, h2, by
        rw [h3]; exact mem_range_flatMap.2 ⟨i, hi, mem_range_flatMap.2 ⟨j, hj, hφ⟩⟩⟩⟩))))
    exact ⟨h4 (fun z => co n p d z 2 a b i j) (by simp), h4 (fun z => co n p d z 3 a b i j) (by simp)⟩
  have e3 : ZZ m n p d X (fam p d (tot0 K p d X z)) := by
    refine ZZ_of_powers hX1 (fun i j hi hj a e ha he => ?_) (fun i j hi hj b e hb hb' he => ?_)
    · exact h0 (fun z => S n fun b => ((X : Int) * b) ^ e * tot0 K p d X z a b i j) (List.mem_append_left _ (List.mem_append_right _ (mem_range_flatMap.2 ⟨i, hi, mem_range_flatMap.2 ⟨j, hj,
        List.mem_append_left _ (mem_range_flatMap.2 ⟨a, ha, List.mem_map.2 ⟨e, List.mem_range.2 he, rfl⟩⟩)⟩⟩)))
    · obtain ⟨b0, rfl⟩ : ∃ b0, b = d + 2 + b0 := ⟨b - (d + 2), by omega⟩
      exact h0 (fun z => S m fun a => (a : Int) ^ e * tot0 K p d X z a (d + 2 + b0) i j) (List.mem_append_left _ (List.mem_append_right _ (mem_range_flatMap.2 ⟨i, hi, mem_range_flatMap.2 ⟨j, hj,
        List.mem_append_right _ (mem_range_flatMap.2 ⟨b0, by omega, List.mem_map.2 ⟨e, List.mem_range.2 he, rfl⟩⟩)⟩⟩)))
  have e4 : ∀ a b a' b', a < m → b < n → a' < m → b' < n → b < b' → G a b = true → G a' b' = true → a ≠ a' → K.J a b a' b' ≠ 0 →
      fam p d (co n p d z 2) a' b' a (X * b) = 0 ∧ fam p d (co n p d z 3) a' b' a (X * b) = 0 := fun a b a' b' h1 h2 h3 h4 h5 h6 h7 h8 h9 => by
    have h4 : ∀ φ, φ ∈ [fun z => fam p d (co n p d z 2) a' b' a (X * b), fun z => fam p d (co n p d z 3) a' b' a (X * b)] → φ z = 0 := fun φ hφ =>
      h0 _ (List.mem_append_right _ (mem_range_flatMap.2 ⟨b, h2, mem_range_flatMap.2 ⟨b', h4, mem_range_flatMap.2 ⟨a, h1, mem_range_flatMap.2 ⟨a', h3, by
        rw [ite_eq_left ⟨h5, h6, h7, h8, h9⟩]; exact hφ⟩⟩⟩⟩))
    exact ⟨h4 (fun z => fam p d (co n p d z 2) a' b' a (X * b)) (by simp), h4 (fun z => fam p d (co n p d z 3) a' b' a (X * b)) (by simp)⟩
  -- the polynomials
  have poly : ∀ tag a b, Q2 p (d + 1) (fam p d (co n p d z tag) a b) := fun _ _ _ => pv_poly _ _ _
  have r0 : ∀ σ a b, σ < 2 → a < m → b < n → ∀ k k', k < p → k' < d + 1 → k < K.ia σ a b ∨ k' < K.jb σ a b → fam p d (co n p d z σ) a b (nA K σ a b k) (X * nB K σ a b k') = 0 :=
    fun σ a b hσ ha hb k k' hk hk' h2 => e1 σ a b k k' hσ ha hb hk hk' (at' K p d X σ σ a b k k') (by rw [ite_eq_left h2]; simp)
  have rC : ∀ σ a b a' b', σ < 2 → a < m → b < n → a' < m → b' < n → a ≠ a' → b ≠ b' → K.J a b a' b' ≠ 0 → fam p d (co n p d z σ) a b a' (X * b') = 0 := fun σ a b a' b' hσ ha hb ha' hb' h3 h4 h5 =>
    vanish_cross hp hn hX1 (poly σ a b) (r0 σ a b hσ ha hb) ha hb ha' hb' h3 h4 h5
  have out : ∀ a b, a < m → b < n → G a b = false → ∀ y v, fam p d (co n p d z 2) a b y v = 0 ∧ fam p d (co n p d z 3) a b y v = 0 := fun a b ha hb hG y v =>
    ⟨pv_zero (fun i j hi hj => (e2 a b ha hb hG i j hi hj).1) y v, pv_zero (fun i j hi hj => (e2 a b ha hb hG i j hi hj).2) y v⟩
  have free : ∀ tag σ a b k k', tag = 2 ∨ tag = 3 → σ < 2 → a < m → b < n → k < p → k' < d + 1 → K.ia σ a b ≤ k → K.jb σ a b ≤ k' → fam p d (co n p d z tag) a b (nA K σ a b k) (X * nB K σ a b k') = 0 := by
    intro tag σ a b k k' ht hσ ha hb hk hk' h1 h2
    by_cases hG : G a b = true
    · refine e1 σ a b k k' hσ ha hb hk hk' (at' K p d X tag σ a b k k') ?_
      rw [ite_eq_right (by omega), ite_eq_left hG]
      rcases ht with rfl | rfl <;> simp
    · have h3 := out a b ha hb (by simpa using hG) (nA K σ a b k) (X * nB K σ a b k')
      rcases ht with rfl | rfl
      · exact h3.1
      · exact h3.2
  have cross : ∀ tag tag', tag = 2 ∨ tag = 3 → tag' = 2 ∨ tag' = 3 → ∀ a b a' b', a < m → b < n → a' < m → b' < n → a ≠ a' → b ≠ b' → K.J a b a' b' ≠ 0 →
      fam p d (co n p d z tag) a b a' (X * b') * fam p d (co n p d z tag') a' b' a (X * b) = 0 := by
    intro tag tag' ht ht' a b a' b' ha hb ha' hb' hne hne' hJ
    have hJ' : K.J a' b' a b ≠ 0 := by rw [K.J_symm]; omega
    by_cases hG : G a b = true
    · by_cases hG' : G a' b' = true
      · rcases Nat.lt_or_gt_of_ne hne' with h1 | h1
        · have h2 := e4 a b a' b' ha hb ha' hb' h1 hG hG' hne hJ
          have h3 : fam p d (co n p d z tag') a' b' a (X * b) = 0 := by rcases ht' with rfl | rfl; exact h2.1; exact h2.2
          rw [h3]; simp
        · have h2 := e4 a' b' a b ha' hb' ha hb h1 hG' hG hne.symm hJ'
          have h3 : fam p d (co n p d z tag) a b a' (X * b') = 0 := by rcases ht with rfl | rfl; exact h2.1; exact h2.2
          rw [h3]; simp
      · have h2 := out a' b' ha' hb' (by simpa using hG') a (X * b)
        have h3 : fam p d (co n p d z tag') a' b' a (X * b) = 0 := by rcases ht' with rfl | rfl; exact h2.1; exact h2.2
        rw [h3]; simp
    · have h2 := out a b ha hb (by simpa using hG) a' (X * b')
      have h3 : fam p d (co n p d z tag) a b a' (X * b') = 0 := by rcases ht with rfl | rfl; exact h2.1; exact h2.2
      rw [h3]; simp
  -- the dual vector vanishes
  have D : ∀ a b i j, a < m → b < n → i < p → j < d + 1 → dual K p d X (co n p d z 3) a b i j = 0 := by
    apply squares_zero
    have f0 := form_dual (p := p) (d := d) (X := X) K (co n p d z 3) (co n p d z 0)
    have f1 := form_dual (p := p) (d := d) (X := X) K (co n p d z 3) (co n p d z 1)
    have f2 := form_dual (p := p) (d := d) (X := X) K (co n p d z 3) (co n p d z 2)
    have f3 := form_dual (p := p) (d := d) (X := X) K (co n p d z 3) (tot0 K p d X z)
    rw [form_cross K fun a b a1 b1 ha hb ha1 hb1 h1 h2 h3 => by
      rw [rC 0 a b a1 b1 (by omega) ha hb ha1 hb1 h1.symm h2.symm (by rw [K.J_symm]; omega)]; simp] at f0
    rw [form_cross K fun a b a1 b1 ha hb ha1 hb1 h1 h2 h3 => by
      rw [rC 1 a b a1 b1 (by omega) ha hb ha1 hb1 h1.symm h2.symm (by rw [K.J_symm]; omega)]; simp] at f1
    rw [form_cross K fun a b a1 b1 ha hb ha1 hb1 h1 h2 h3 => cross 3 2 (Or.inr rfl) (Or.inl rfl) a1 b1 a b ha1 hb1 ha hb h1 h2 h3] at f2
    rw [form_moments K (fun a b _ _ => poly 3 a b) e3] at f3
    have h1 : ∀ a b i j, dual K p d X (co n p d z 3) a b i j * dual K p d X (co n p d z 3) a b i j = tot0 K p d X z a b i j * dual K p d X (co n p d z 3) a b i j
        + ((-1) * (co n p d z 0 a b i j * dual K p d X (co n p d z 3) a b i j) + ((-1) * (co n p d z 1 a b i j * dual K p d X (co n p d z 3) a b i j) + (-1) * (co n p d z 2 a b i j * dual K p d X (co n p d z 3) a b i j))) := fun a b i j => by
      unfold tot0; grind
    simp only [h1, S_add, S_mul]
    rw [f0, f1, f2, f3]; rfl
  -- the sum of the first three families vanishes
  have T0 : ∀ a b, a < m → b < n → ∀ y v, fam p d (tot0 K p d X z) a b y v = fam p d (co n p d z 0) a b y v + fam p d (co n p d z 1) a b y v + fam p d (co n p d z 2) a b y v := by
    intro a b ha hb y v
    unfold fam tot0
    rw [pv_add p (d + 1) (fun i j => co n p d z 0 a b i j + co n p d z 1 a b i j + co n p d z 2 a b i j) (fun i j => dual K p d X (co n p d z 3) a b i j),
      pv_add p (d + 1) (fun i j => co n p d z 0 a b i j + co n p d z 1 a b i j) (fun i j => co n p d z 2 a b i j), pv_add p (d + 1) (fun i j => co n p d z 0 a b i j) (fun i j => co n p d z 1 a b i j),
      pv_zero (fun i j hi hj => D a b i j ha hb hi hj), Int.add_zero]
  have Z := descent K (by omega) p _ e3 fun a b a' b' ha hb ha' hb' h3 h4 h5 => by
    have h6 := cross 2 2 (Or.inl rfl) (Or.inl rfl) a b a' b' ha hb ha' hb' h3 h4 h5
    have h7 : K.J a' b' a b ≠ 0 := by rw [K.J_symm]; omega
    rw [T0 a b ha hb, T0 a' b' ha' hb', rC 0 a b a' b' (by omega) ha hb ha' hb' h3 h4 h5, rC 1 a b a' b' (by omega) ha hb ha' hb' h3 h4 h5,
      rC 0 a' b' a b (by omega) ha' hb' ha hb h3.symm h4.symm h7, rC 1 a' b' a b (by omega) ha' hb' ha hb h3.symm h4.symm h7]
    grind
  have V : ∀ tag a b, tag < 3 → a < m → b < n → ∀ y v, fam p d (co n p d z tag) a b y v = 0 := by
    intro tag a b ht ha hb
    have h1 := three_zero (K := K) hp hn hX1 ha hb (r := fun σ => fam p d (co n p d z σ) a b) (l := fam p d (co n p d z 2) a b) (fun σ => poly σ a b) (fun σ k k' hσ => r0 σ a b hσ ha hb k k')
      (fun σ k k' hσ hk hk' => free 2 σ a b k k' (Or.inl rfl) hσ ha hb hk hk') fun y v => by have := Z a b ha hb y v; rw [T0 a b ha hb] at this; exact this
    by_cases h6 : tag = 2
    · subst h6; exact h1.2
    · exact h1.1 tag (by omega)
  -- the fourth family vanishes as well
  have W := second hp hn (by omega) (co n p d z 3) (dual_zero D) (cross 3 3 (Or.inr rfl) (Or.inr rfl)) fun σ a b k k' hσ ha hb hk hk' h1 h2 => free 3 σ a b k k' (Or.inr rfl) hσ ha hb hk hk' h1 h2
  obtain ⟨tag, a, b, i, j, ht, ha, hb, hi, hj, rfl⟩ := cd_ex hu
  apply hz
  by_cases h3 : tag = 3
  · subst h3; exact W a b i j ha hb hi hj
  · exact pv_inj (V tag a b (by omega) ha hb) i j hi hj
end BookCrossing.Order
