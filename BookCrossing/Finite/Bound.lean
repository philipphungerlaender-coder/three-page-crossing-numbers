import BookCrossing.Finite.Sets
import BookCrossing.Cyclic.Fast
/-!
A lower bound for the cost of `n ≥ 7` types by induction on `n`. It is larger if `n` is not divisible by 3.

If the set contains one type from each of three lists `X`, `Y`, `Z`, these three types are removed: together they have cost at least 9 with every type.
Otherwise one of the three lists does not occur, and a quadratic form gives the bound for `n ≥ 10`.
-/
namespace BookCrossing.Finite
open BookCrossing BookCrossing.Cyclic

/-! ### Quadratic forms -/
/-- a type `i` with a weight and a vector -/
structure Ve where
  i : Nat
  w : Nat
  v : List Int
/-- A certificate for a list of types: `2 ⟨u, v⟩ + w u + w v + 6 E ≤ 2 E D` for all pairs and `⟨u, u⟩ + b ≤ 6 E + 9 w u`. The inner product has the weights `G`. -/
structure QC where
  E : Nat
  b : Nat
  G : List Nat
  F : List Ve
namespace QC
def pairT (A : Mat) (Q : QC) (x y : Ve) : Bool := decide (2 * dot Q.G x.v y.v + ((x.w + y.w + 6 * Q.E : Nat) : Int) ≤ ((2 * (Q.E * A.D x.i y.i) : Nat) : Int))
noncomputable def check (A : Mat) (Q : QC) : Bool :=
  and (Nat.blt (4 * Q.E) (10 * Q.b)) (and (Q.F.all fun x => decide (dot Q.G x.v x.v + (Q.b : Int) ≤ ((6 * Q.E + 9 * x.w : Nat) : Int))) (allP (Q.pairT A) Q.F))
theorem bound {A : Mat} (sym : ∀ i j, A.D i j = A.D j i) {Q : QC} (h : Q.check A = true) {T : List Nat} (hT : ∀ t, t ∈ T → ∃ x, x ∈ Q.F ∧ x.i = t) (hn : 10 ≤ T.length) :
    3 * (T.length * T.length) + 5 ≤ 2 * cost A.D T + 9 * T.length := by
  unfold check at h
  rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨h1, h2, h3⟩ := h
  have h1 : 4 * Q.E < 10 * Q.b := Nat.le_of_ble_eq_true h1
  have h3 := allP_sound (Q.pairT A) (fun x y h => by
    unfold pairT at h ⊢
    rw [decide_eq_true_eq] at h ⊢
    rw [dot_symm, sym, Nat.add_comm y.w x.w]; exact h) Q.F h3
  let e : Nat → Ve := fun t => if h : ∃ x, x ∈ Q.F ∧ x.i = t then Classical.choose h else ⟨0, 0, []⟩
  have he : ∀ t, t ∈ T → e t ∈ Q.F ∧ (e t).i = t := by
    intro t ht
    have h := hT t ht
    have : e t = Classical.choose h := dite_eq_left h
    rw [this]; exact Classical.choose_spec h
  let f : Nat → Nat → Int := fun y z => 2 * dot Q.G (e y).v (e z).v + (((e y).w : Int) + ((e z).w + ((6 * Q.E : Nat) : Int)))
  have g1 : pairs f T ≤ pairs (fun y z => ((2 * Q.E : Nat) : Int) * (A.D y z : Int)) T := by
    apply pairs_mono'; intro y hy z hz
    have h4 := h3 _ (he y hy).1 _ (he z hz).1
    unfold pairT at h4
    rw [decide_eq_true_eq, (he y hy).2, (he z hz).2, ← Nat.mul_assoc] at h4
    show 2 * dot Q.G (e y).v (e z).v + (((e y).w : Int) + ((e z).w + ((6 * Q.E : Nat) : Int))) ≤ _
    rw [← Int.natCast_mul]; omega
  rw [pairs_smul, cost_pairs sym] at g1
  have g2 := dsum_eq_pairs f (fun y z => by show 2 * dot _ _ _ + _ = 2 * dot _ _ _ + _; rw [dot_symm]; omega) T
  have g3 : dsum f T = 2 * dsum (fun y z => dot Q.G (e y).v (e z).v) T + (2 * (T.length * lsum (fun y => ((e y).w : Int)) T) + ((6 * Q.E : Nat) : Int) * (T.length * T.length)) := by
    show dsum (fun y z => 2 * dot Q.G (e y).v (e z).v + (((e y).w : Int) + ((e z).w + ((6 * Q.E : Nat) : Int)))) T = _
    rw [dsum_add (fun y z => 2 * dot Q.G (e y).v (e z).v), dsum_smul, dsum_add (fun y _ => ((e y).w : Int)), dsum_add (fun _ z => ((e z).w : Int)) (fun _ _ => ((6 * Q.E : Nat) : Int)), dsum_const]
    have a1 : dsum (fun y _ => ((e y).w : Int)) T = T.length * lsum (fun y => ((e y).w : Int)) T := by
      show lsum (fun y => lsum (fun _ => ((e y).w : Int)) T) T = _
      rw [lsum_ext fun y => lsum_const ((e y).w : Int) T, lsum_smul_right, Int.mul_comm]
    have a2 : dsum (fun _ z => ((e z).w : Int)) T = T.length * lsum (fun y => ((e y).w : Int)) T := by
      show lsum (fun _ => lsum (fun z => ((e z).w : Int)) T) T = _
      rw [lsum_const, Int.mul_comm]
    rw [a1, a2]; omega
  have g4 := dsum_dot T Q.G fun y => (e y).v
  have g5 : lsum (fun y => f y y) T ≤ 20 * lsum (fun y => ((e y).w : Int)) T + ((18 * Q.E : Nat) - 2 * (Q.b : Int)) * T.length := by
    rw [← lsum_const, ← lsum_smul, ← lsum_add]
    apply lsum_mono; intro y hy
    have h4 := h2 _ (he y hy).1
    rw [decide_eq_true_eq] at h4
    show 2 * dot Q.G (e y).v (e y).v + (((e y).w : Int) + ((e y).w + ((6 * Q.E : Nat) : Int))) ≤ _
    omega
  have g6 : 0 ≤ lsum (fun y => ((e y).w : Int)) T := lsum_nonneg fun y _ => Int.natCast_nonneg _
  have g7 := Int.mul_nonneg (show (0 : Int) ≤ T.length - 10 by omega) g6
  generalize lsum (fun y => ((e y).w : Int)) T = W at *
  generalize dsum (fun y z => dot Q.G (e y).v (e z).v) T = Z at *
  generalize pairs f T = p at *
  generalize lsum (fun y => f y y) T = q at *
  rw [g3] at g2
  apply Classical.byContradiction; intro hc
  have c1 : 2 * (cost A.D T : Int) + 9 * T.length ≤ 3 * (T.length * T.length) + 4 := by
    have : ((2 * cost A.D T + 9 * T.length : Nat) : Int) ≤ ((3 * (T.length * T.length) + 4 : Nat) : Int) := Int.ofNat_le.mpr (by omega)
    simpa using this
  generalize (cost A.D T : Int) = c at *
  have hn' : (10 : Int) ≤ T.length := by omega
  have h1' : 4 * (Q.E : Int) < 10 * (Q.b : Int) := by omega
  generalize (T.length : Int) = n at *
  have c2 := Int.mul_le_mul_of_nonneg_left c1 (Int.natCast_nonneg Q.E)
  have c3 := Int.mul_le_mul_of_nonneg_left hn' (Int.natCast_nonneg Q.b)
  simp only [Int.natCast_mul, Int.cast_ofNat_Int] at g1 g2 g5
  generalize (Q.E : Int) = E at *
  generalize (Q.b : Int) = b at *
  have e1 : (n - 10) * W = n * W - 10 * W := by grind
  have e2 : E * (2 * c + 9 * n) = 2 * (E * c) + 9 * (E * n) := by grind
  have e3 : E * (3 * (n * n) + 4) = 3 * (E * (n * n)) + 4 * E := by grind
  have e4 : (18 * E - 2 * b) * n = 18 * (E * n) - 2 * (b * n) := by grind
  have e5 : 6 * E * (n * n) = 6 * (E * (n * n)) := by grind
  have e6 : 2 * E * c = 2 * (E * c) := by grind
  rw [e1] at g7; rw [e2, e3] at c2; rw [e4] at g5; rw [e5] at g2; rw [e6] at g1
  omega
end QC

/-! ### Three types that can be removed -/
/-- three types from the lists `X`, `Y`, `Z` are different and have cost at least 9 with every type -/
def good (A : Mat) (X Y Z : List Nat) : Bool :=
  X.all fun a => Y.all fun b => Z.all fun c => !(Nat.beq a b) && (!(Nat.beq a c) && (!(Nat.beq b c) && (List.range A.N).all fun t => Nat.ble 9 (A.D a t + A.D b t + A.D c t)))
/-- every type is in the list `X` or has a vector -/
def covers (N : Nat) (X : List Nat) (Q : QC) : Bool := (List.range N).all fun t => X.contains t || Q.F.any fun x => Nat.beq x.i t
theorem covers_spec {N : Nat} {X : List Nat} {Q : QC} (h : covers N X Q = true) {t : Nat} (ht : t < N) (hX : t ∉ X) : ∃ x, x ∈ Q.F ∧ x.i = t := by
  unfold covers at h
  rw [List.all_eq_true] at h
  have h1 := h t (List.mem_range.mpr ht)
  rw [Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true] at h1
  rcases h1 with h1 | ⟨x, h1, h2⟩
  · exact absurd h1 hX
  · exact ⟨x, h1, beq_true h2⟩
theorem cost_remove {A : Mat} (sym : ∀ i j, A.D i j = A.D j i) {T : List Nat} {a b c : Nat} (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : ∀ t, t ∈ T → 9 ≤ A.D a t + A.D b t + A.D c t) : ∃ S, S.length + 3 = T.length ∧ (∀ x, x ∈ S → x ∈ T) ∧ cost A.D S + 9 * S.length ≤ cost A.D T := by
  have p1 := List.perm_cons_erase ha
  have hb1 : b ∈ T.erase a := (List.mem_cons.mp (p1.mem_iff.mp hb)).resolve_left fun e => hab e.symm
  have hc1 : c ∈ T.erase a := (List.mem_cons.mp (p1.mem_iff.mp hc)).resolve_left fun e => hac e.symm
  have p2 := List.perm_cons_erase hb1
  have hc2 : c ∈ (T.erase a).erase b := (List.mem_cons.mp (p2.mem_iff.mp hc1)).resolve_left fun e => hbc e.symm
  have p3 := List.perm_cons_erase hc2
  generalize ((T.erase a).erase b).erase c = S at p3
  have p : T.Perm (a :: b :: c :: S) := p1.trans ((p2.trans (p3.cons b)).cons a)
  have hS : ∀ x, x ∈ S → x ∈ T := fun x hx => p.mem_iff.mpr (by simp [hx])
  refine ⟨S, by rw [p.length_eq]; rfl, hS, ?_⟩
  rw [cost_perm sym p]
  have key : ∀ S : List Nat, (∀ x, x ∈ S → 9 ≤ A.D a x + A.D b x + A.D c x) → 9 * S.length ≤ cs A.D S a + cs A.D S b + cs A.D S c := by
    intro S
    induction S with
    | nil => intro _; exact Nat.zero_le _
    | cons u S ih =>
      intro h
      have h1 := ih fun x hx => h x (by simp [hx])
      have h2 := h u (by simp)
      simp only [cs, List.length_cons]
      rw [sym u a, sym u b, sym u c]; omega
  have := key S fun x hx => h x (hS x hx)
  simp only [cost, cs]; omega

/-- the bound for all `n ≥ 7` -/
theorem bound_all {A : Mat} (sym : ∀ i j, A.D i j = A.D j i) (m7 : ∀ T : List Nat, T.length = 7 → (∀ x, x ∈ T → x < A.N) → 45 ≤ cost A.D T) (m8 : ∀ T : List Nat, T.length = 8 → (∀ x, x ∈ T → x < A.N) → 63 ≤ cost A.D T)
    {X Y Z : List Nat} {Q1 Q2 Q3 : QC} (hg : good A X Y Z = true) (c1 : covers A.N X Q1 = true) (c2 : covers A.N Y Q2 = true) (c3 : covers A.N Z Q3 = true)
    (q1 : Q1.check A = true) (q2 : Q2.check A = true) (q3 : Q3.check A = true) :
    ∀ (n : Nat) (T : List Nat), T.length = n → 7 ≤ n → (∀ x, x ∈ T → x < A.N) → 3 * (n * n) + (if n % 3 = 0 then 0 else 6) ≤ 2 * cost A.D T + 9 * n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro T hT h7 hN
    by_cases e7 : n = 7
    · have := m7 T (by omega) hN; rw [e7]; show 3 * (7 * 7) + 6 ≤ _; omega
    by_cases e8 : n = 8
    · have := m8 T (by omega) hN; rw [e8]; show 3 * (8 * 8) + 6 ≤ _; omega
    by_cases e9 : n = 9
    · obtain ⟨x, S, p, -, h2⟩ := remove sym (T := T) (by intro e; rw [e] at hT; simp at hT; omega) hN
      have hl := p.length_eq
      rw [List.length_cons] at hl
      have := m8 S (by omega) fun y hy => hN y (p.mem_iff.mpr (List.mem_cons_of_mem _ hy))
      rw [hT, e9] at h2; rw [e9]; show 3 * (9 * 9) + 0 ≤ _; omega
    have fin : ∀ Q : QC, Q.check A = true → (∀ t, t ∈ T → ∃ x, x ∈ Q.F ∧ x.i = t) → 3 * (n * n) + (if n % 3 = 0 then 0 else 6) ≤ 2 * cost A.D T + 9 * n := by
      intro Q hQ hc
      have h := QC.bound sym hQ hc (by omega)
      rw [hT] at h
      have h6 : 3 * (n * n) + 6 ≤ 2 * cost A.D T + 9 * n := by
        rcases Nat.mod_two_eq_zero_or_one n with h2 | h2
        · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
          have e : 2 * k * (2 * k) = 4 * (k * k) := by grind
          rw [e] at h ⊢; omega
        · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
          have e : (2 * k + 1) * (2 * k + 1) = 4 * (k * k) + 4 * k + 1 := by grind
          rw [e] at h ⊢; omega
      split <;> omega
    by_cases hX : ∃ a, a ∈ X ∧ a ∈ T
    · by_cases hY : ∃ b, b ∈ Y ∧ b ∈ T
      · by_cases hZ : ∃ c, c ∈ Z ∧ c ∈ T
        · obtain ⟨a, a1, a2⟩ := hX
          obtain ⟨b, b1, b2⟩ := hY
          obtain ⟨c, d1, d2⟩ := hZ
          unfold good at hg
          rw [List.all_eq_true] at hg
          have h4 := hg a a1
          rw [List.all_eq_true] at h4
          have h5 := h4 b b1
          rw [List.all_eq_true] at h5
          have h6 := h5 c d1
          rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at h6
          have ne : ∀ {x y : Nat}, (!(Nat.beq x y)) = true → x ≠ y := by
            intro x y h e
            rw [e, Nat.beq_refl] at h; exact absurd h (by decide)
          obtain ⟨S, s1, s2, s3⟩ := cost_remove sym a2 b2 d2 (ne h6.1) (ne h6.2.1) (ne h6.2.2.1) fun t ht => ble_true (h6.2.2.2 t (List.mem_range.mpr (hN t ht)))
          obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
          have h8 := ih k (by omega) S (by omega) (by omega) fun x hx => hN x (s2 x hx)
          have e : (k + 3) * (k + 3) = k * k + 6 * k + 9 := by grind
          have e' : S.length = k := by omega
          rw [Nat.add_mod_right, e]
          rw [e'] at s3
          generalize (if k % 3 = 0 then 0 else 6 : Nat) = r at *
          omega
        · exact fin Q3 q3 fun t ht => covers_spec c3 (hN t ht) fun h => hZ ⟨t, h, ht⟩
      · exact fin Q2 q2 fun t ht => covers_spec c2 (hN t ht) fun h => hY ⟨t, h, ht⟩
    · exact fin Q1 q1 fun t ht => covers_spec c1 (hN t ht) fun h => hX ⟨t, h, ht⟩

/-! ### Reduction of a list of types -/
/-- the matrix is a lower bound for the crossings of the types in a list; `a.2` is the index of the type `a.1` -/
noncomputable def redP (A : Mat) (m : Nat) (a b : Ent × Nat) : Bool := and (Nat.ble a.1.d b.1.d) (Nat.ble (A.D a.2 b.2) (crD m (Nat.sub b.1.d a.1.d) (uncode a.1.c) (uncode b.1.c)))
noncomputable def red (A : Mat) (m : Nat) (F : List (Ent × Nat)) : Bool := and (Nat.blt (Nat.mul m m) 128) (and (F.all fun a => Nat.blt a.2 A.N) (allP (redP A m) F))
theorem reduce {ι : Type} {A : Mat} (sym : ∀ i j, A.D i j = A.D j i) {m : Nat} {F : List (Ent × Nat)} (h : red A m F = true) (T : List ι) (co : ι → ι → Int) (e : ι → Ent) (he : ∀ y, y ∈ T → e y ∈ F.map Prod.fst)
    (hco : ∀ y, y ∈ T → ∀ z, z ∈ T → co y z = ((e y).cr m (e z) : Int)) : ∃ S : List Nat, S.length = T.length ∧ (∀ x, x ∈ S → x < A.N) ∧ (cost A.D S : Int) ≤ pairs co T := by
  unfold red at h
  rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hm, h1, h2⟩ := h
  have hm : m * m < 128 := Nat.le_of_ble_eq_true hm
  have h3 := allP_sound' (redP A m) (fun a b => A.D a.2 b.2 ≤ a.1.cr m b.1) (fun a b h => by
    unfold redP at h
    rw [Bool.and_eq_true] at h
    have h4 := Nat.le_of_ble_eq_true h.2
    have h5 := crD_eq hm (Nat.le_of_ble_eq_true h.1) (uncode a.1.c) (uncode b.1.c) (fun i _ => uncode_lt _ i) (fun i _ => uncode_lt _ i)
    show _ ≤ crT m a.1.d (uncode a.1.c) b.1.d (uncode b.1.c)
    rw [← h5]; exact h4) (fun a b h => by
    show _ ≤ crT m b.1.d (uncode b.1.c) a.1.d (uncode a.1.c)
    rw [sym, crT_symm]; exact h) F h2
  let g : ι → Nat := fun y => open Classical in if h : ∃ i, (e y, i) ∈ F then Classical.choose h else 0
  have hg : ∀ y, y ∈ T → (e y, g y) ∈ F := by
    intro y hy
    obtain ⟨x, hx, h4⟩ := List.mem_map.mp (he y hy)
    have h : ∃ i, (e y, i) ∈ F := ⟨x.2, by rw [← h4]; exact hx⟩
    have : g y = Classical.choose h := dite_eq_left h
    rw [this]; exact Classical.choose_spec h
  refine ⟨T.map g, List.length_map _, fun x hx => ?_, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact Nat.le_of_ble_eq_true (h1 _ (hg y hy))
  · rw [← cost_pairs sym, pairs_map]
    apply pairs_mono'; intro y hy z hz
    rw [hco y hy z hz]; exact Int.ofNat_le.mpr (h3 _ (hg y hy) _ (hg z hz))
end BookCrossing.Finite
