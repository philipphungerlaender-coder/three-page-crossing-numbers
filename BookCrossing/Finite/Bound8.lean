import BookCrossing.Finite.Bound
/-!
The exact lower bound for `m = 8`: the cost of `n ≥ 4` types is at least `(7 n² - 21 n - 6 + r) / 6` with `r = 0`, `2`, `8` for `n ≡ 0`, `1`, `2` modulo 3. The proof is by induction on `n`.

There are three products `X × Y × Z` of lists of types. If the set contains one type from each list of a product, these three types are removed: together they have cost at least 7 with every type.
Otherwise one list of every product does not occur, and a quadratic form gives the bound for `n ≥ 9`.
-/
namespace BookCrossing.Finite
open BookCrossing BookCrossing.Cyclic
open BookCrossing.K6.Exact (pk)

/-- the additional term of the bound -/
def r8 (n : Nat) : Nat := if n % 3 = 0 then 0 else if n % 3 = 1 then 2 else 8
/-- the bound for `n` types with cost `c` -/
def B8 (n c : Nat) : Prop := 7 * (n * n) + r8 n ≤ 6 * c + 21 * n + 6

/-! ### Quadratic forms -/
/-- A certificate for a list of types: `2 ⟨u, v⟩ + w u + w v + 14 E ≤ 6 E D` for all pairs, and three upper bounds for `⟨u, u⟩`. The inner product has the weights `G`. -/
structure QF where
  E : Nat
  G : List Nat
  F : List Ve
namespace QF
variable (A : Mat) (Q : QF)
structure Ok : Prop where
  pair : ∀ x, x ∈ Q.F → ∀ y, y ∈ Q.F → 2 * dot Q.G x.v y.v + ((x.w + y.w + 14 * Q.E : Nat) : Int) ≤ ((6 * (Q.E * A.D x.i y.i) : Nat) : Int)
  one : ∀ x, x ∈ Q.F → dot Q.G x.v x.v ≤ ((14 * Q.E + 10 * x.w : Nat) : Int) ∧ dot Q.G x.v x.v < ((15 * Q.E + 9 * x.w : Nat) : Int) ∧ 3 * dot Q.G x.v x.v < ((46 * Q.E + 24 * x.w : Nat) : Int)
  pos : 0 < Q.E
variable {A Q}
theorem bound (sym : ∀ i j, A.D i j = A.D j i) (h : Q.Ok A) {T : List Nat} (hT : ∀ t, t ∈ T → ∃ x, x ∈ Q.F ∧ x.i = t) (hn : 9 ≤ T.length) : B8 T.length (cost A.D T) := by
  let e : Nat → Ve := fun t => if h : ∃ x, x ∈ Q.F ∧ x.i = t then Classical.choose h else ⟨0, 0, []⟩
  have he : ∀ t, t ∈ T → e t ∈ Q.F ∧ (e t).i = t := by
    intro t ht
    have h := hT t ht
    have : e t = Classical.choose h := dite_eq_left h
    rw [this]; exact Classical.choose_spec h
  let f : Nat → Nat → Int := fun y z => 2 * dot Q.G (e y).v (e z).v + (((e y).w : Int) + ((e z).w + ((14 * Q.E : Nat) : Int)))
  have g1 : pairs f T ≤ pairs (fun y z => ((6 * Q.E : Nat) : Int) * (A.D y z : Int)) T := by
    apply pairs_mono'; intro y hy z hz
    have h4 := h.pair _ (he y hy).1 _ (he z hz).1
    rw [(he y hy).2, (he z hz).2, ← Nat.mul_assoc] at h4
    show 2 * dot Q.G (e y).v (e z).v + (((e y).w : Int) + ((e z).w + ((14 * Q.E : Nat) : Int))) ≤ _
    rw [← Int.natCast_mul]; omega
  rw [pairs_smul, cost_pairs sym] at g1
  have g2 := dsum_eq_pairs f (fun y z => by show 2 * dot _ _ _ + _ = 2 * dot _ _ _ + _; rw [dot_symm]; omega) T
  have a1 : dsum (fun y _ => ((e y).w : Int)) T = T.length * lsum (fun y => ((e y).w : Int)) T := by
    show lsum (fun y => lsum (fun _ => ((e y).w : Int)) T) T = _
    rw [lsum_ext fun y => lsum_const ((e y).w : Int) T, lsum_smul_right, Int.mul_comm]
  have a2 : dsum (fun _ z => ((e z).w : Int)) T = T.length * lsum (fun y => ((e y).w : Int)) T := by
    show lsum (fun _ => lsum (fun z => ((e z).w : Int)) T) T = _
    rw [lsum_const, Int.mul_comm]
  have g3 : dsum f T = 2 * dsum (fun y z => dot Q.G (e y).v (e z).v) T + (2 * (T.length * lsum (fun y => ((e y).w : Int)) T) + ((14 * Q.E : Nat) : Int) * (T.length * T.length)) := by
    show dsum (fun y z => 2 * dot Q.G (e y).v (e z).v + (((e y).w : Int) + ((e z).w + ((14 * Q.E : Nat) : Int)))) T = _
    rw [dsum_add (fun y z => 2 * dot Q.G (e y).v (e z).v), dsum_smul, dsum_add (fun y _ => ((e y).w : Int)), dsum_add (fun _ z => ((e z).w : Int)) (fun _ _ => ((14 * Q.E : Nat) : Int)), dsum_const, a1, a2]; omega
  have g4 := dsum_dot T Q.G fun y => (e y).v
  have g5 : lsum (fun y => f y y) T = 2 * lsum (fun y => dot Q.G (e y).v (e y).v) T + (2 * lsum (fun y => ((e y).w : Int)) T + ((14 * Q.E : Nat) : Int) * T.length) := by
    rw [← lsum_const, ← lsum_smul, ← lsum_smul, ← lsum_add, ← lsum_add]
    apply lsum_ext; intro y
    show 2 * dot Q.G (e y).v (e y).v + (((e y).w : Int) + ((e y).w + ((14 * Q.E : Nat) : Int))) = _
    omega
  have g6 : 0 ≤ lsum (fun y => ((e y).w : Int)) T := lsum_nonneg fun y _ => Int.natCast_nonneg _
  -- the three bounds for the sum of the squares
  have k1 : lsum (fun y => dot Q.G (e y).v (e y).v) T ≤ 14 * (Q.E : Int) * T.length + 10 * lsum (fun y => ((e y).w : Int)) T := by
    rw [← lsum_const, ← lsum_smul, ← lsum_add]
    apply lsum_mono; intro y hy; have := (h.one _ (he y hy).1).1; omega
  have k2 : lsum (fun y => dot Q.G (e y).v (e y).v) T ≤ (15 * (Q.E : Int) - 1) * T.length + 9 * lsum (fun y => ((e y).w : Int)) T := by
    rw [← lsum_const, ← lsum_smul, ← lsum_add]
    apply lsum_mono; intro y hy; have := (h.one _ (he y hy).1).2.1; omega
  have k3 : 3 * lsum (fun y => dot Q.G (e y).v (e y).v) T ≤ (46 * (Q.E : Int) - 1) * T.length + 24 * lsum (fun y => ((e y).w : Int)) T := by
    rw [← lsum_const, ← lsum_smul, ← lsum_smul, ← lsum_add]
    apply lsum_mono; intro y hy; have := (h.one _ (he y hy).1).2.2; omega
  have hE := h.pos
  generalize lsum (fun y => ((e y).w : Int)) T = W at *
  generalize dsum (fun y z => dot Q.G (e y).v (e z).v) T = Z at *
  generalize lsum (fun y => dot Q.G (e y).v (e y).v) T = q at *
  generalize lsum (fun y => f y y) T = qf at *
  generalize pairs f T = p at *
  rw [g3, g5] at g2
  generalize cost A.D T = c at *
  -- the main inequality
  have key : 7 * ((Q.E : Int) * (T.length * T.length)) + (T.length * W - W) ≤ 6 * (Q.E * c) + 7 * (Q.E * T.length) + q := by
    have e1 : ((14 * Q.E : Nat) : Int) * ((T.length : Int) * T.length) = 14 * (Q.E * (T.length * T.length)) := by rw [Int.natCast_mul, Int.mul_assoc]; rfl
    have e2 : ((14 * Q.E : Nat) : Int) * (T.length : Int) = 14 * (Q.E * T.length) := by rw [Int.natCast_mul, Int.mul_assoc]; rfl
    have e3 : ((6 * Q.E : Nat) : Int) * (c : Int) = 6 * (Q.E * c) := by rw [Int.natCast_mul, Int.mul_assoc]; rfl
    rw [e1, e2] at g2; rw [e3] at g1; omega
  unfold B8 r8
  by_cases h9 : T.length = 9
  · rw [h9] at key k3 ⊢
    have : 61 < c := by
      apply Nat.lt_of_not_le; intro hc
      have := Nat.mul_le_mul_left Q.E hc
      have e : ((Q.E * c : Nat) : Int) = Q.E * c := Int.natCast_mul _ _
      rw [← e] at key; omega
    simp; omega
  by_cases h10 : T.length = 10
  · rw [h10] at key k2 ⊢
    have : 80 < c := by
      apply Nat.lt_of_not_le; intro hc
      have := Nat.mul_le_mul_left Q.E hc
      have e : ((Q.E * c : Nat) : Int) = Q.E * c := Int.natCast_mul _ _
      rw [← e] at key; omega
    simp; omega
  have h11 : 11 ≤ T.length := by omega
  generalize T.length = n at *
  have g7 := Int.mul_nonneg (show (0 : Int) ≤ (n : Int) - 11 by omega) g6
  have e4 : ((n : Int) - 11) * W = n * W - 11 * W := Int.sub_mul _ _ _
  rw [e4] at g7
  have k4 : (Q.E : Int) * (7 * (n * n)) ≤ Q.E * (6 * c + 21 * n) := by
    have e1 : 14 * (Q.E : Int) * n = 14 * (Q.E * n) := Int.mul_assoc _ _ _
    have e2 : (Q.E : Int) * (7 * (n * n)) = 7 * (Q.E * (n * n)) := by grind
    have e3 : (Q.E : Int) * (6 * c + 21 * n) = 6 * (Q.E * c) + 21 * (Q.E * n) := by grind
    rw [e1] at k1; rw [e2, e3]; omega
  have k5 := Int.le_of_mul_le_mul_left k4 (show (0 : Int) < Q.E by omega)
  have k6 : 7 * (n * n) ≤ 6 * c + 21 * n := by
    have e : ((7 * (n * n) : Nat) : Int) = 7 * (n * n) := by simp only [Int.natCast_mul]; rfl
    omega
  have m2 : n * n % 2 = n % 2 := by rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [Nat.mul_mod, h]
  have m3 : n * n % 3 = (n % 3) * (n % 3) % 3 := Nat.mul_mod n n 3
  generalize n * n = s at *
  rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with c0 | c0 | c0 <;> rw [c0] at m3 ⊢ <;> simp at m3 ⊢ <;> omega

/-! ### Fast evaluation -/
theorem dot_nat {o : Nat} {G : List Nat} {u v : List Int} (hu : u.length = G.length ∧ ∀ z, z ∈ u → 0 ≤ z + o) (hv : v.length = G.length ∧ ∀ z, z ∈ v → 0 ≤ z + o) :
    dot G u v = (dotN (scale G (nat o u)) (nat o v) : Int) - ((o * sumL (scale G (nat o u)) : Nat) : Int) - ((o * sumL (scale G (nat o v)) : Nat) : Int) + ((o * o * sumL G : Nat) : Int) := by
  have h := dot_low o G (nat o u) (nat o v) (by rw [length_nat]; exact hu.1) (by rw [length_nat]; exact hv.1)
  rw [low_nat o u hu.2, low_nat o v hv.2] at h
  rw [h]; simp only [Int.natCast_mul]
/-- the inequality for a pair; `v` is the row of the first type -/
noncomputable def pairN (Q : QF) (o v : Nat) (X : List Nat) (hx wx : Nat) (y : Ve) : Bool :=
  Nat.ble (Nat.add (Nat.mul 2 (Nat.add (Nat.mul (Nat.mul o o) (sumL Q.G)) (dotN X (nat o y.v)))) (Nat.add wx (Nat.add y.w (Nat.mul 14 Q.E))))
    (Nat.add (Nat.mul 6 (Nat.mul Q.E (dg v y.i))) (Nat.mul 2 (Nat.add hx (Nat.mul o (sumL (scale Q.G (nat o y.v)))))))
noncomputable def pairs2 (Q : QF) (o w M R : Nat) (x y : Ve) : Bool := pairN Q o (row w M R x.i) (scale Q.G (nat o x.v)) (Nat.mul o (sumL (scale Q.G (nat o x.v)))) x.w y
noncomputable def oneN (A : Mat) (Q : QF) (o : Nat) (x : Ve) : Bool :=
  and (Nat.blt x.i A.N) (and (and (Nat.beq x.v.length Q.G.length) (x.v.all fun z => decide (0 ≤ z + o)))
    (and (decide (dot Q.G x.v x.v ≤ ((14 * Q.E + 10 * x.w : Nat) : Int))) (and (decide (dot Q.G x.v x.v < ((15 * Q.E + 9 * x.w : Nat) : Int))) (decide (3 * dot Q.G x.v x.v < ((46 * Q.E + 24 * x.w : Nat) : Int))))))
/-- everything that is checked for a certificate -/
noncomputable def check (A : Mat) (Q : QF) (o w M : Nat) : Bool := and (Nat.blt 0 Q.E) (and (Q.F.all (oneN A Q o)) (allP (pairs2 Q o w M A.R) Q.F))
theorem check_sound {w O H M E o : Nat} (P : Par A w O H M E) (h : check A Q o w M = true) : Q.Ok A := by
  unfold check at h
  rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨h0, h1, h2⟩ := h
  have h1' : ∀ x, x ∈ Q.F → x.i < A.N ∧ (x.v.length = Q.G.length ∧ ∀ z, z ∈ x.v → 0 ≤ z + o) ∧ dot Q.G x.v x.v ≤ ((14 * Q.E + 10 * x.w : Nat) : Int) ∧ dot Q.G x.v x.v < ((15 * Q.E + 9 * x.w : Nat) : Int) ∧ 3 * dot Q.G x.v x.v < ((46 * Q.E + 24 * x.w : Nat) : Int) := by
    intro x hx
    have h3 := h1 x hx
    unfold oneN at h3
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq] at h3
    exact ⟨Nat.le_of_ble_eq_true h3.1, ⟨beq_true h3.2.1.1, fun z hz => by have := h3.2.1.2 z hz; rw [decide_eq_true_eq] at this; exact this⟩, h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2⟩
  refine ⟨fun x hx y hy => ?_, fun x hx => (h1' x hx).2.2, Nat.le_of_ble_eq_true h0⟩
  refine allP_sound' (pairs2 Q o w M A.R) (fun x y => x.i < A.N ∧ (x.v.length = Q.G.length ∧ ∀ z, z ∈ x.v → 0 ≤ z + o) → y.i < A.N ∧ (y.v.length = Q.G.length ∧ ∀ z, z ∈ y.v → 0 ≤ z + o) →
    2 * dot Q.G x.v y.v + ((x.w + y.w + 14 * Q.E : Nat) : Int) ≤ ((6 * (Q.E * A.D x.i y.i) : Nat) : Int)) (fun x y h hx hy => ?_) (fun x y h hx hy => ?_) Q.F h2 x hx y hy ⟨(h1' x hx).1, (h1' x hx).2.1⟩ ⟨(h1' y hy).1, (h1' y hy).2.1⟩
  · have h3 : 2 * (o * o * sumL Q.G + dotN (scale Q.G (nat o x.v)) (nat o y.v)) + (x.w + (y.w + 14 * Q.E)) ≤ 6 * (Q.E * dg (row w M A.R x.i) y.i) + 2 * (o * sumL (scale Q.G (nat o x.v)) + o * sumL (scale Q.G (nat o y.v))) := Nat.le_of_ble_eq_true h
    rw [dg_eq (row_eq P hx.1) (fun i _ => Nat.lt_of_le_of_lt (P.le _ i) (by decide)) hy.1] at h3
    rw [dot_nat hx.2 hy.2]; omega
  · have h3 := h hy hx
    rw [dot_symm, P.sym]; omega
end QF

/-! ### Three types that can be removed -/
/-- three types from the lists `X`, `Y`, `Z` are different and have cost at least 7 with every type -/
def good7 (A : Mat) (X Y Z : List Nat) : Bool :=
  X.all fun a => Y.all fun b => Z.all fun c => !(Nat.beq a b) && (!(Nat.beq a c) && (!(Nat.beq b c) && (List.range A.N).all fun t => Nat.ble 7 (A.D a t + A.D b t + A.D c t)))
theorem cost_remove7 {A : Mat} (sym : ∀ i j, A.D i j = A.D j i) {T : List Nat} {a b c : Nat} (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : ∀ t, t ∈ T → 7 ≤ A.D a t + A.D b t + A.D c t) : ∃ S, S.length + 3 = T.length ∧ (∀ x, x ∈ S → x ∈ T) ∧ cost A.D S + 7 * S.length ≤ cost A.D T := by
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
  have key : ∀ S : List Nat, (∀ x, x ∈ S → 7 ≤ A.D a x + A.D b x + A.D c x) → 7 * S.length ≤ cs A.D S a + cs A.D S b + cs A.D S c := by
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

/-- a product of three lists of types -/
structure Prod3 where
  X : List Nat
  Y : List Nat
  Z : List Nat
/-- no type of the list `L` occurs in `T` -/
def Miss (L T : List Nat) : Prop := ∀ t, t ∈ T → t ∉ L
/-- the bound for lists of at least 9 types that contain no type of the list `L` -/
def Leaf (A : Mat) (L : List Nat) : Prop := ∀ T : List Nat, 9 ≤ T.length → (∀ t, t ∈ T → t < A.N) → Miss L T → B8 T.length (cost A.D T)
/-- every type is in one of the three lists or has a vector -/
def covers3 (N : Nat) (L1 L2 L3 : List Nat) (Q : QF) : Bool := (List.range N).all fun t => L1.contains t || (L2.contains t || (L3.contains t || Q.F.any fun x => Nat.beq x.i t))
theorem leaf_of {A : Mat} {w O H M E o : Nat} (P : Par A w O H M E) {L1 L2 L3 : List Nat} {Q : QF} (hc : covers3 A.N L1 L2 L3 Q = true) (h : QF.check A Q o w M = true) : Leaf A (L1 ++ (L2 ++ L3)) := by
  intro T h9 hN hT
  refine QF.bound P.sym (QF.check_sound P h) (fun t ht => ?_) h9
  unfold covers3 at hc
  rw [List.all_eq_true] at hc
  have h1 := hc t (List.mem_range.mpr (hN t ht))
  have h2 := hT t ht
  rw [List.mem_append, List.mem_append] at h2
  rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, List.contains_iff_mem, List.contains_iff_mem, List.contains_iff_mem, List.any_eq_true] at h1
  rcases h1 with h1 | h1 | h1 | ⟨x, h1, h3⟩
  · exact absurd (.inl h1) h2
  · exact absurd (.inr (.inl h1)) h2
  · exact absurd (.inr (.inr h1)) h2
  · exact ⟨x, h1, beq_true h3⟩

theorem B8.step {n c d : Nat} (h : B8 n d) (hc : d + 7 * n ≤ c) : B8 (n + 3) c := by
  unfold B8 r8 at *
  have e : (n + 3) * (n + 3) = n * n + 6 * n + 9 := by grind
  rw [Nat.add_mod_right, e]
  generalize (if n % 3 = 0 then 0 else if n % 3 = 1 then 2 else 8 : Nat) = r at *
  omega

/-- the bound for all `n ≥ 4` -/
theorem bound8 {A : Mat} (sym : ∀ i j, A.D i j = A.D j i) (m4 : ∀ T : List Nat, T.length = 4 → (∀ x, x ∈ T → x < A.N) → 4 ≤ cost A.D T) (m5 : ∀ T : List Nat, T.length = 5 → (∀ x, x ∈ T → x < A.N) → 12 ≤ cost A.D T)
    (m6 : ∀ T : List Nat, T.length = 6 → (∀ x, x ∈ T → x < A.N) → 20 ≤ cost A.D T) (m7 : ∀ T : List Nat, T.length = 7 → (∀ x, x ∈ T → x < A.N) → 32 ≤ cost A.D T)
    (m8 : ∀ T : List Nat, T.length = 8 → (∀ x, x ∈ T → x < A.N) → 47 ≤ cost A.D T) (P1 P2 P3 : Prod3) (hg : ∀ P, P ∈ [P1, P2, P3] → good7 A P.X P.Y P.Z = true)
    (H : ∀ a, a ∈ [P1.X, P1.Y, P1.Z] → ∀ b, b ∈ [P2.X, P2.Y, P2.Z] → ∀ c, c ∈ [P3.X, P3.Y, P3.Z] → Leaf A (a ++ (b ++ c))) :
    ∀ (n : Nat) (T : List Nat), T.length = n → 4 ≤ n → (∀ x, x ∈ T → x < A.N) → B8 n (cost A.D T) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro T hT h4 hN
    by_cases e4 : n = 4
    · have := m4 T (by omega) hN; rw [e4]; show 7 * (4 * 4) + 2 ≤ _; omega
    by_cases e5 : n = 5
    · have := m5 T (by omega) hN; rw [e5]; show 7 * (5 * 5) + 8 ≤ _; omega
    by_cases e6 : n = 6
    · have := m6 T (by omega) hN; rw [e6]; show 7 * (6 * 6) + 0 ≤ _; omega
    by_cases e7 : n = 7
    · have := m7 T (by omega) hN; rw [e7]; show 7 * (7 * 7) + 2 ≤ _; omega
    by_cases e8 : n = 8
    · have := m8 T (by omega) hN; rw [e8]; show 7 * (8 * 8) + 8 ≤ _; omega
    -- three types can be removed, or a list of the product does not occur
    have one : ∀ P, P ∈ [P1, P2, P3] → B8 n (cost A.D T) ∨ ∃ a, a ∈ [P.X, P.Y, P.Z] ∧ Miss a T := by
      intro P hP
      by_cases hX : ∃ a, a ∈ P.X ∧ a ∈ T
      · by_cases hY : ∃ b, b ∈ P.Y ∧ b ∈ T
        · by_cases hZ : ∃ c, c ∈ P.Z ∧ c ∈ T
          · left
            obtain ⟨a, a1, a2⟩ := hX
            obtain ⟨b, b1, b2⟩ := hY
            obtain ⟨c, d1, d2⟩ := hZ
            have hg := hg P hP
            unfold good7 at hg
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
            obtain ⟨S, s1, s2, s3⟩ := cost_remove7 sym a2 b2 d2 (ne h6.1) (ne h6.2.1) (ne h6.2.2.1) fun t ht => ble_true (h6.2.2.2 t (List.mem_range.mpr (hN t ht)))
            obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
            have e' : S.length = k := by omega
            rw [e'] at s3
            exact (ih k (by omega) S e' (by omega) fun x hx => hN x (s2 x hx)).step s3
          · exact .inr ⟨P.Z, by simp, fun t ht hc => hZ ⟨t, hc, ht⟩⟩
        · exact .inr ⟨P.Y, by simp, fun t ht hc => hY ⟨t, hc, ht⟩⟩
      · exact .inr ⟨P.X, by simp, fun t ht hc => hX ⟨t, hc, ht⟩⟩
    rcases one P1 (by simp) with h1 | ⟨a, a1, a2⟩
    · exact h1
    rcases one P2 (by simp) with h1 | ⟨b, b1, b2⟩
    · exact h1
    rcases one P3 (by simp) with h1 | ⟨c, c1, c2⟩
    · exact h1
    have := H a a1 b b1 c c1 T (by omega) hN fun t ht hc => by
      rw [List.mem_append, List.mem_append] at hc
      rcases hc with hc | hc | hc
      · exact a2 t ht hc
      · exact b2 t ht hc
      · exact c2 t ht hc
    rw [hT] at this; exact this
end BookCrossing.Finite
