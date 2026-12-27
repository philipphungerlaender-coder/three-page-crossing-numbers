import BookCrossing.K9.Remove
/-!
# The lower bound for `K_{9,n}`

Let `T` be a list of `n ≥ 15` types. After removing `k` triples a list `T0` remains that misses a part of every cluster (`remove`).
If `k = 0`, the first bound of the certificate is large enough. If `k > 0` and every triple has at least `9 n₀ + 3` crossings with the `n₀` types of `T0`, the second bound is large enough.
Otherwise a triple has at most `9 n₀ + 2` crossings with `T0`. Then all types of `T0`, except for at most two, are in the short list, and the bounds from `Remove.lean` are used (`bound`).
-/
namespace BookCrossing.K9
open BookCrossing BookCrossing.Check BookCrossing.Cyclic

theorem exists_least {P : Nat → Prop} : ∀ n, P n → ∃ m, P m ∧ ∀ i, P i → m ≤ i := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases h : ∃ i, i < n ∧ P i
    · obtain ⟨i, h1, h2⟩ := h; exact ih i h1 h2
    · exact ⟨n, hn, fun i hi => Classical.byContradiction fun c => h ⟨i, by omega, hi⟩⟩
theorem ex_not {ι : Type} {T : List ι} {P : ι → Prop} (h : ¬∀ y, y ∈ T → P y) : ∃ y, y ∈ T ∧ ¬P y :=
  Classical.byContradiction fun c => h fun y hy => Classical.byContradiction fun c' => c ⟨y, hy, c'⟩

/-- If the sum of the numbers `s y ≥ 9` is at most `9 n + 2`, at most two elements do not have the property `P0`. -/
theorem few {ι : Type} (s : ι → Nat) (hs : ∀ y, 9 ≤ s y) (P0 P1 P2 : ι → Prop) (hc : ∀ y, (9 ≤ s y ∧ P0 y) ∨ (10 ≤ s y ∧ P1 y) ∨ (11 ≤ s y ∧ P2 y) ∨ 12 ≤ s y)
    (T : List ι) (g : Nat) (hg : g ≤ 2) (h : lsum (fun y => (s y : Int)) T = 9 * T.length + g) :
    (∀ y, y ∈ T → P0 y) ∨ (∃ x A, T.Perm (x :: A) ∧ (∀ y, y ∈ A → P0 y) ∧ (P1 x ∧ 1 ≤ g ∨ P2 x ∧ g = 2)) ∨ (∃ x x' A, T.Perm (x :: x' :: A) ∧ (∀ y, y ∈ A → P0 y) ∧ P1 x ∧ P1 x' ∧ g = 2) := by
  have low : ∀ A : List ι, 9 * (A.length : Int) ≤ lsum (fun y => (s y : Int)) A := fun A => by
    rw [← lsum_const]; exact lsum_mono fun y _ => by have := hs y; omega
  have big : ∀ y, ¬P0 y → 10 ≤ s y := fun y hy => by rcases hc y with h | h | h | h <;> first | exact absurd h.2 hy | omega
  by_cases a : ∀ y, y ∈ T → P0 y
  · exact .inl a
  right
  obtain ⟨x, x1, x2⟩ := ex_not a
  obtain ⟨A, p⟩ := perm_cons x1
  rw [lsum_perm _ p, p.length_eq] at h
  simp only [lsum, List.length_cons, Int.natCast_add] at h
  have lx := big x x2
  have lA := low A
  by_cases b : ∀ y, y ∈ A → P0 y
  · left
    refine ⟨x, A, p, b, ?_⟩
    rcases hc x with h1 | h1 | h1 | h1
    · exact absurd h1.2 x2
    · exact .inl ⟨h1.2, by omega⟩
    · exact .inr ⟨h1.2, by omega⟩
    · omega
  right
  obtain ⟨x', y1, y2⟩ := ex_not b
  obtain ⟨B, p'⟩ := perm_cons y1
  rw [lsum_perm _ p', p'.length_eq] at h
  simp only [lsum, List.length_cons, Int.natCast_add] at h
  have lx' := big x' y2
  have lB := low B
  refine ⟨x, x', B, p.trans (p'.cons x), ?_, ?_, ?_, by omega⟩
  · apply Classical.byContradiction; intro c
    obtain ⟨z, z1, z2⟩ := ex_not c
    obtain ⟨D, p2⟩ := perm_cons z1
    rw [lsum_perm _ p2, p2.length_eq] at h
    simp only [lsum, List.length_cons, Int.natCast_add] at h
    have lz := big z z2
    have lD := low D
    omega
  · rcases hc x with h1 | h1 | h1 | h1
    · exact absurd h1.2 x2
    · exact h1.2
    · omega
    · omega
  · rcases hc x' with h1 | h1 | h1 | h1
    · exact absurd h1.2 y2
    · exact h1.2
    · omega
    · omega

/-- the part `j` of a cluster as the first part of a triple in the base cluster -/
theorem Tri.at {c j : Nat} {x : Nat → Ty 9} (h : Tri c x) (hj : j < 3) : ∃ y1 y2, Base (fwd (c % 6) j) (x j) y1 y2 ∧ ∀ y, S3 x y = Ty.co (x j) y + (Ty.co y1 y + Ty.co y2 y) := by
  obtain ⟨-, b0, b1, b2⟩ := h.bases
  match j, hj with
  | 0, _ => exact ⟨_, _, b0, fun y => rfl⟩
  | 1, _ => exact ⟨_, _, b1, fun y => by unfold S3; omega⟩
  | 2, _ => exact ⟨_, _, b2, fun y => by unfold S3; omega⟩
theorem base_mem {p : Nat} (hp : p < 3) {b : Nat} (hb : b ∈ base.getD p []) : ∃ i, ((⟨3 * p, b, []⟩ : Ent), i) ∈ F0 := by
  have h := List.all_eq_true.mp (base_F0 p hp) b hb
  rw [List.any_eq_true] at h
  obtain ⟨⟨⟨d, c, v⟩, i⟩, h1, h2⟩ := h
  rw [Bool.and_eq_true, Bool.and_eq_true, List.isEmpty_iff] at h2
  have e1 : d = 3 * p := Nat.eq_of_beq_eq_true h2.1
  have e2 : c = b := Nat.eq_of_beq_eq_true h2.2.1
  have e3 : v = [] := h2.2.2
  rw [e1, e2, e3] at h1
  exact ⟨i, h1⟩
theorem base_cr {p p' : Nat} (hp : p < 3) (h : p' < p) {a b : Nat} (ha : a ∈ base.getD p' []) (hb : b ∈ base.getD p []) : (⟨3 * p', a, []⟩ : Ent).cr 9 ⟨3 * p, b, []⟩ = 0 := by
  have h1 := Nat.eq_of_beq_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (base_zero p hp p' h) a ha) b hb)
  have h2 := crD_eq (m := 9) (d := 3 * p') (d' := 3 * p) (by decide) (by omega) (uncode a) (uncode b) (fun i _ => uncode_lt _ i) (fun i _ => uncode_lt _ i)
  show crT 9 (3 * p') (uncode a) (3 * p) (uncode b) = 0
  rw [← h2]; exact h1

/-- the case in which all types are in the short list -/
theorem bound_short {c j : Nat} {x : Nat → Ty 9} (h : Tri c x) (hj : j < 3) (T : List (Ty 9)) (hT : ∀ y, y ∈ T → ∃ i, (ent9 (fwd (c % 6) j) (x j) y, i) ∈ F0) (h4 : 4 ≤ T.length)
    {g : Int} (hg : lsum (fun y => (S3 x y : Int)) T = 9 * T.length + g) :
    3 * ((T.length : Int) * T.length) + ((if T.length % 3 = 0 then 0 else 6 : Nat) : Int) ≤ 2 * pairs (fun x y => (Ty.co x y : Int)) T + 9 * T.length + 2 * g := by
  obtain ⟨y1, y2, B, hS⟩ := h.at hj
  generalize fwd (c % 6) j = w at *
  generalize x j = y0 at *
  have hco := co_ent9 w y0
  have e0 : ent9 w y0 y0 = ⟨3 * 0, cd w y0, []⟩ := by unfold ent9; rw [dist_self]
  have e1 : ent9 w y0 y1 = ⟨3 * 1, cd w y1, []⟩ := by unfold ent9; rw [B.d1]
  have e2 : ent9 w y0 y2 = ⟨3 * 2, cd w y2, []⟩ := by unfold ent9; rw [B.d2]
  have z1 : Ty.co y0 y1 = 0 := by rw [hco, e0, e1]; exact base_cr (by decide) (by decide) B.b0 B.b1
  have z2 : Ty.co y0 y2 = 0 := by rw [hco, e0, e2]; exact base_cr (by decide) (by decide) B.b0 B.b2
  have z3 : Ty.co y1 y2 = 0 := by rw [hco, e1, e2]; exact base_cr (by decide) (by decide) B.b1 B.b2
  have h1 := bound_F0 (y0 :: y1 :: y2 :: T) (ent9 w y0) (fun y hy => by
    simp only [List.mem_cons] at hy
    rcases hy with rfl | rfl | rfl | hy
    · rw [e0]; exact base_mem (by decide) B.b0
    · rw [e1]; exact base_mem (by decide) B.b1
    · rw [e2]; exact base_mem (by decide) B.b2
    · exact hT y hy) hco (by simp only [List.length_cons]; omega)
  have h2 : lsum (fun y => (S3 x y : Int)) T = lsum (fun y => (Ty.co y0 y : Int)) T + (lsum (fun y => (Ty.co y1 y : Int)) T + lsum (fun y => (Ty.co y2 y : Int)) T) := by
    rw [← lsum_add, ← lsum_add]; exact lsum_ext (fun y => by rw [hS]; simp only [Int.natCast_add]) T
  have h3 : (y0 :: y1 :: y2 :: T).length = T.length + 3 := rfl
  rw [h3, Nat.add_mod_right] at h1
  generalize ((if T.length % 3 = 0 then 0 else 6 : Nat) : Int) = r at *
  simp only [pairs, lsum, z1, z2, z3] at h1
  have e3 : ((T.length + 3 : Nat) : Int) * ((T.length + 3 : Nat) : Int) = (T.length : Int) * T.length + 6 * T.length + 9 := by simp only [Int.natCast_add]; grind
  rw [e3] at h1
  omega

/-- `(a - t) ^ 2 ≥ 0` -/
theorem tangent (a t : Int) : 2 * t * a - t * t ≤ a * a := by
  have h := mul_self_nonneg (a - t)
  have e : (a - t) * (a - t) = a * a - 2 * t * a + t * t := by grind
  omega

/-- The lower bound for lists of at least 15 types, up to 1. -/
theorem bound (T : List (Ty 9)) (hn : 15 ≤ T.length) : 3 * ((T.length : Int) * T.length) + ((if T.length % 3 = 0 then 0 else 6 : Nat) : Int) ≤ 2 * pairs (fun x y => (Ty.co x y : Int)) T + 9 * T.length + 1 := by
  obtain ⟨T0, R, k, p, hR, hI, H⟩ := remove T.length T rfl
  have len : T.length = T0.length + 3 * k := by rw [p.length_eq, List.length_append, hR]
  by_cases hk : k = 0
  · -- no triple
    subst hk
    have hR : R = [] := List.eq_nil_of_length_eq_zero hR
    rw [hR, List.append_nil] at p
    have h1 := hI.one
    have h2 : pairs (fun x y : Ty 9 => (Ty.co x y : Int)) T = pairs (fun x y : Ty 9 => (Ty.co x y : Int)) T0 := pairs_perm _ (fun x y => by rw [Ty.co_symm]) p
    have h3 := tangent T0.length 16
    have e : T.length = T0.length := by omega
    rw [h2, e]; rw [e] at hn
    generalize pairs (fun x y : Ty 9 => (Ty.co x y : Int)) T0 = P at *
    generalize (T0.length : Int) * T0.length = q at *
    generalize T0.length = n at *
    split <;> omega
  -- the bound for `T` follows from a bound for `T0`
  have final : ∀ g : Nat, (∀ c x, Tri c x → 9 * (T0.length : Int) + g ≤ lsum (fun y => (S3 x y : Int)) T0) →
      3 * ((T0.length : Int) * T0.length) + ((if T0.length % 3 = 0 then 0 else 6 : Nat) : Int) ≤ 2 * pairs (fun x y => (Ty.co x y : Int)) T0 + 9 * T0.length + 2 * ((k : Int) * g) + 1 →
      3 * ((T.length : Int) * T.length) + ((if T.length % 3 = 0 then 0 else 6 : Nat) : Int) ≤ 2 * pairs (fun x y => (Ty.co x y : Int)) T + 9 * T.length + 1 := by
    intro g hg h
    have h1 := H g hg
    have e1 : T.length % 3 = T0.length % 3 := by omega
    have e2 : (T.length : Int) * T.length = T0.length * T0.length + 6 * (k * T0.length) + 9 * (k * k) := by
      rw [len]; simp only [Int.natCast_add, Int.natCast_mul]; grind
    rw [e1, e2]
    generalize ((if T0.length % 3 = 0 then 0 else 6 : Nat) : Int) = r at *
    omega
  by_cases far : ∀ c x, Tri c x → 9 * (T0.length : Int) + 3 ≤ lsum (fun y => (S3 x y : Int)) T0
  · -- all triples have many crossings with `T0`
    have h1 := hI.two
    generalize hQ : lsum (fun x : Ty 9 => (qf (code 9 (rel x)) : Int)) T0 = Q at *
    have hq : ∀ c x, Tri c x → 9 * (T0.length : Int) + Q ≤ lsum (fun y => (S3 x y : Int)) T0 := fun c x h => by
      rw [← hQ, ← lsum_const, ← lsum_add]
      exact lsum_mono fun y _ => by have := h.value y; omega
    refine final (max 3 Q.toNat) (fun c x h => ?_) ?_
    · have a := far c x h; have b := hq c x h; omega
    · have h2 : (k : Int) * 3 + Q ≤ k * ((max 3 Q.toNat : Nat) : Int) + 3 := by
        obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
        have a1 : (i : Int) * 3 ≤ i * ((max 3 Q.toNat : Nat) : Int) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        simp only [Int.natCast_add, Int.add_mul]; omega
      have h2' : 2 * ((k : Int) * 3) + Q ≤ 2 * (k * ((max 3 Q.toNat : Nat) : Int)) + 3 := by
        obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
        have a1 : (i : Int) * 3 ≤ i * ((max 3 Q.toNat : Nat) : Int) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        simp only [Int.natCast_add, Int.add_mul]; omega
      have h3 := tangent T0.length 13
      have h4 := mul_self_nonneg (T0.length : Int)
      generalize (k : Int) * ((max 3 Q.toNat : Nat) : Int) = G at *
      generalize pairs (fun x y : Ty 9 => (Ty.co x y : Int)) T0 = P at *
      generalize (T0.length : Int) * T0.length = q at *
      rw [len] at hn
      generalize T0.length = n at *
      split
      · omega
      · have h16 : 16 ≤ n + 3 * k := by omega
        omega
  -- a triple with few crossings with `T0`
  obtain ⟨c0, x0, far⟩ : ∃ c x, Tri c x ∧ lsum (fun y => (S3 x y : Int)) T0 < 9 * (T0.length : Int) + 3 := by
    apply Classical.byContradiction; intro h; apply far; intro c x hx
    apply Classical.byContradiction; intro h'; exact h ⟨c, x, hx, by omega⟩
  have low : ∀ c x, Tri c x → 9 * (T0.length : Int) ≤ lsum (fun y => (S3 x y : Int)) T0 := fun c x h => by
    rw [← lsum_const]; exact lsum_mono fun y _ => by have := h.nine y; omega
  obtain ⟨g, ⟨c, x, hx, hg⟩, least⟩ := exists_least (P := fun g => ∃ c x, Tri c x ∧ lsum (fun y => (S3 x y : Int)) T0 = 9 * (T0.length : Int) + g) (lsum (fun y => (S3 x0 y : Int)) T0 - 9 * T0.length).toNat
    ⟨c0, x0, far.1, by have := low c0 x0 far.1; omega⟩
  have hg2 : g ≤ 2 := by
    have := least _ ⟨c0, x0, far.1, show _ = 9 * (T0.length : Int) + ((lsum (fun y => (S3 x0 y : Int)) T0 - 9 * T0.length).toNat : Nat) by have := low c0 x0 far.1; omega⟩
    have := low c0 x0 far.1; omega
  refine final g (fun c' x' h => ?_) ?_
  · have h1 := low c' x' h
    have h2 := least (lsum (fun y => (S3 x' y : Int)) T0 - 9 * T0.length).toNat ⟨c', x', h, by omega⟩
    omega
  have nn := pairs_nonneg (G := fun x y : Ty 9 => (Ty.co x y : Int)) (fun _ _ => Int.natCast_nonneg _) T0
  have kg : (g : Int) ≤ k * g := by
    have : (1 : Int) * g ≤ k * g := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega
  by_cases h3 : T0.length ≤ 3
  · -- few types
    generalize (k : Int) * g = G at *
    generalize pairs (fun x y : Ty 9 => (Ty.co x y : Int)) T0 = P at *
    generalize T0.length = n at *
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3) with rfl | rfl | rfl | rfl <;> simp <;> omega
  -- the frame starts at the missing part
  obtain ⟨j, hj, miss⟩ := hI c hx.1
  have hS : ∀ y, y ∈ T0 → (∃ i, (ent9 (fwd (c % 6) j) (x j) y, i) ∈ F0) → Short (ent9 (fwd (c % 6) j) (x j)) y := fun y hy ⟨i, h⟩ => ⟨i, h, fun ⟨h1, h2⟩ => by
    obtain ⟨a, b⟩ := hx.part hj h1 h2
    exact miss y hy a b⟩
  have hco := co_ent9 (fwd (c % 6) j) (x j)
  have he : ∀ y, (ent9 (fwd (c % 6) j) (x j) y).d < 9 := fun y => dist_lt (x j) y
  have inl : ∀ (L : List (List NX)) y, (∃ u, u ∈ L.getD (dist (x j) y) [] ∧ u.c = cd (fwd (c % 6) j) y) → ∃ u, InL L (ent9 (fwd (c % 6) j) (x j)) y u := fun L y ⟨u, h1, h2⟩ => ⟨u, h1, by rw [h2]; rfl⟩
  rcases few (S3 x) hx.nine _ _ _ (hx.classes hj) T0 g hg2 hg with h | ⟨z, A, pz, hA, h⟩ | ⟨z, z', A, pz, hA, h1, h2, hg'⟩
  · -- all types are in the short list
    have h1 := bound_short hx hj T0 h (by omega) hg
    omega
  · have hA' : ∀ y, y ∈ A → Short (ent9 (fwd (c % 6) j) (x j)) y := fun y hy => hS y (pz.mem_iff.mpr (List.mem_cons_of_mem _ hy)) (hA y hy)
    have lz : T0.length = A.length + 1 := pz.length_eq
    have ez : pairs (fun x y : Ty 9 => (Ty.co x y : Int)) T0 = pairs (fun x y : Ty 9 => (Ty.co x y : Int)) (z :: A) := pairs_perm _ (fun x y => by rw [Ty.co_symm]) pz
    have e2 : (T0.length : Int) * T0.length = A.length * A.length + 2 * A.length + 1 := by rw [lz]; simp only [Int.natCast_add]; grind
    rw [len] at hn
    rcases h with ⟨h, h1⟩ | ⟨h, h1⟩
    · -- one type with 10 crossings
      obtain ⟨u, hu⟩ := inl _ z h
      have h2 := bound_X _ hco he z A hA' hu (by omega)
      have kg : (k : Int) ≤ k * g := by
        have : (k : Int) * 1 ≤ k * g := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
      rw [ez, e2]
      rw [lz] at hn ⊢
      generalize (k : Int) * g = G at *
      generalize pairs (fun x y : Ty 9 => (Ty.co x y : Int)) (z :: A) = P at *
      generalize (A.length : Int) * A.length = q at *
      generalize A.length = n at *
      split <;> omega
    · -- one type with 11 crossings
      obtain ⟨u, hu⟩ := inl _ z h
      have h2 := bound_Y _ hco he z A hA' hu (by omega)
      rw [ez, e2]
      rw [lz] at hn ⊢
      rw [h1]
      generalize pairs (fun x y : Ty 9 => (Ty.co x y : Int)) (z :: A) = P at *
      generalize (A.length : Int) * A.length = q at *
      generalize A.length = n at *
      split <;> omega
  · -- two types with 10 crossings
    have hA' : ∀ y, y ∈ A → Short (ent9 (fwd (c % 6) j) (x j)) y := fun y hy => hS y (pz.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy))) (hA y hy)
    have lz : T0.length = A.length + 2 := pz.length_eq
    have ez : pairs (fun x y : Ty 9 => (Ty.co x y : Int)) T0 = pairs (fun x y : Ty 9 => (Ty.co x y : Int)) (z :: z' :: A) := pairs_perm _ (fun x y => by rw [Ty.co_symm]) pz
    have e2 : (T0.length : Int) * T0.length = A.length * A.length + 4 * A.length + 4 := by rw [lz]; simp only [Int.natCast_add]; grind
    rw [len] at hn
    obtain ⟨u, hu⟩ := inl _ z h1
    obtain ⟨u', hu'⟩ := inl _ z' h2
    have h2 := bound_XX _ hco he z z' A hA' hu hu' (by omega)
    rw [ez, e2]
    rw [lz] at hn ⊢
    rw [hg']
    generalize pairs (fun x y : Ty 9 => (Ty.co x y : Int)) (z :: z' :: A) = P at *
    generalize (A.length : Int) * A.length = q at *
    generalize A.length = n at *
    split <;> omega

/-- The lower bound for all lists of types. -/
theorem bound_all (T : List (Ty 9)) : 3 * ((T.length : Int) * T.length) ≤ 2 * pairs (fun x y => (Ty.co x y : Int)) T + 9 * T.length + 15 := by
  obtain ⟨T0, R, k, p, hR, hI, H⟩ := remove T.length T rfl
  have len : T.length = T0.length + 3 * k := by rw [p.length_eq, List.length_append, hR]
  have h1 := H 0 fun c x h => by
    rw [← lsum_const, Int.natCast_zero, Int.add_zero]
    rw [lsum_const, ← lsum_const]
    exact lsum_mono fun y _ => by have := h.nine y; omega
  have h2 := hI.one
  have h3 := tangent T0.length 0
  have e2 : (T.length : Int) * T.length = T0.length * T0.length + 6 * (k * T0.length) + 9 * (k * k) := by
    rw [len]; simp only [Int.natCast_add, Int.natCast_mul]; grind
  have h4 : (T0.length : Int) ≤ T0.length * T0.length := by
    rcases Nat.eq_zero_or_pos T0.length with h | h
    · rw [h]; simp
    · have : (1 : Int) * T0.length ≤ T0.length * T0.length := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
  rw [e2]
  omega
end BookCrossing.K9
