import BookCrossing.K6.Exact.Energy
/-! The proof by induction on the number of types. The results of the two searches are hypotheses here. "Set" always means a list up to the order of its elements. -/
namespace BookCrossing.K6.Exact
open BookCrossing

/-- all elements are types -/
def Rng (T : List Nat) : Prop := ∀ t, t ∈ T → t < 4374
theorem Rng.perm {T T' : List Nat} (h : Rng T) (p : T.Perm T') : Rng T' := fun t ht => h t (p.mem_iff.mpr ht)
theorem Rng.left {A B : List Nat} (h : Rng (A ++ B)) : Rng A := fun t ht => h t (List.mem_append_left _ ht)
theorem Rng.right {A B : List Nat} (h : Rng (A ++ B)) : Rng B := fun t ht => h t (List.mem_append_right _ ht)
theorem Rng.tail {a : Nat} {B : List Nat} (h : Rng (a :: B)) : Rng B := fun t ht => h t (List.mem_cons_of_mem _ ht)
theorem Rng.erase {T : List Nat} (h : Rng T) (r : Nat) : Rng (T.erase r) := fun t ht => h t (List.mem_of_mem_erase ht)

/-- `T` arises from `S` by adding elements one after the other; `E` says which steps are allowed -/
inductive Reach (E : List Nat → Nat → Prop) : List Nat → List Nat → Prop
  | refl (S : List Nat) : Reach E S S
  | step {S T : List Nat} {s : Nat} : E S s → Reach E (s :: S) T → Reach E S T
theorem Reach.snoc {E : List Nat → Nat → Prop} {S T : List Nat} {s : Nat} (h : Reach E S T) (hs : E T s) : Reach E S (s :: T) := by
  induction h with
  | refl S => exact .step hs (.refl _)
  | step h1 _ ih => exact .step h1 (ih hs)

/-! ### First kind of steps: the energy stays at most 1 -/
/-- `s` can be added to `S` -/
def Low (S : List Nat) (s : Nat) : Prop := s < 4374 ∧ en (s :: S) ≤ 1
theorem reach_perm {S' T' : List Nat} (h : Reach Low S' T') : ∀ {S : List Nat}, S.Perm S' → ∃ T, Reach Low S T ∧ T.Perm T' := by
  induction h with
  | refl S' => intro S p; exact ⟨S, .refl S, p⟩
  | step h1 _ ih =>
    intro S p
    obtain ⟨T, h2, h3⟩ := ih (p.cons _)
    exact ⟨T, .step ⟨h1.1, by rw [en_perm (p.cons _)]; exact h1.2⟩ h2, h3⟩
/-- every set with energy at most 1 arises in this way from a single element -/
theorem exists_reach : ∀ (n : Nat) (T : List Nat), T.length = n + 1 → Rng T → en T ≤ 1 → ∃ x T', x < 4374 ∧ Reach Low [x] T' ∧ T'.Perm T
  | 0, T, h, hr, _ => by
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp h
    exact ⟨x, [x], hr x (by simp), .refl _, .refl _⟩
  | n + 1, T, h, hr, he => by
    obtain ⟨r, h1, h2⟩ := removal_all T (by omega) he
    have h3 := List.perm_cons_erase h1
    have h4 : (T.erase r).length = n + 1 := by have := h3.length_eq; rw [List.length_cons] at this; omega
    obtain ⟨x, T', h5, h6, h7⟩ := exists_reach n (T.erase r) h4 (hr.erase r) (by rw [en_erase h1]; exact h2)
    have h8 : (r :: T').Perm T := (h7.cons r).trans h3.symm
    exact ⟨x, r :: T', h5, h6.snoc ⟨hr r h1, by rw [en_perm h8]; exact he⟩, h8⟩
/-- every set that can be reached from `S` has the property `C` -/
def Cov (C : List Nat → Prop) (S : List Nat) : Prop := ∀ T, Reach Low S T → C T
theorem Cov.perm {C : List Nat → Prop} (hC : ∀ {T T' : List Nat}, T.Perm T' → C T → C T') {S S' : List Nat} (h : Cov C S) (p : S.Perm S') : Cov C S' := by
  intro T' h1
  obtain ⟨T, h2, h3⟩ := reach_perm h1 p
  exact hC h3 (h T h2)
theorem Cov.step {C : List Nat → Prop} {S : List Nat} {s : Nat} (h : Cov C S) (hs : Low S s) : Cov C (s :: S) := fun T h1 => h T (.step hs h1)
theorem Cov.intro {C : List Nat → Prop} {S : List Nat} (h0 : C S) (h : ∀ s, Low S s → Cov C (s :: S)) : Cov C S := by
  intro T h1
  cases h1 with
  | refl => exact h0
  | step h2 h3 => exact h _ h2 T h3

/-! ### Second kind of steps: the new element has the greatest cost among the elements outside `P` -/
/-- `s` can be added to `R ++ P`; for equal costs the index decides -/
def Canon (P R : List Nat) (s : Nat) : Prop :=
  s < 4374 ∧ en (s :: (R ++ P)) ≤ 1 ∧ ∀ t, t ∈ R → dg (s :: (R ++ P)) t < dg (s :: (R ++ P)) s ∨ (dg (s :: (R ++ P)) t = dg (s :: (R ++ P)) s ∧ t ≤ s)
theorem exists_max (f : Nat → Int) : ∀ L : List Nat, L ≠ [] → ∃ r, r ∈ L ∧ ∀ t, t ∈ L → f t < f r ∨ (f t = f r ∧ t ≤ r)
  | [], h => absurd rfl h
  | [a], _ => ⟨a, by simp, fun t ht => by rw [List.mem_singleton.mp ht]; exact .inr ⟨rfl, Nat.le_refl _⟩⟩
  | a :: b :: L, _ => by
    obtain ⟨r, h1, h2⟩ := exists_max f (b :: L) (by simp)
    by_cases c : f a < f r ∨ (f a = f r ∧ a ≤ r)
    · refine ⟨r, List.mem_cons_of_mem _ h1, fun t ht => ?_⟩
      rcases List.mem_cons.mp ht with e | e
      · rw [e]; exact c
      · exact h2 t e
    · refine ⟨a, by simp, fun t ht => ?_⟩
      rcases List.mem_cons.mp ht with e | e
      · rw [e]; exact .inr ⟨rfl, Nat.le_refl _⟩
      · have := h2 t e; omega
/-- Every set that contains `P` and has energy at most 1 arises in this way, if `P` has negative energy and smaller sets have energy at least -1. -/
theorem exists_canon (P : List Nat) (hP : en P ≤ -1) : ∀ (n : Nat) (R : List Nat), R.length = n → Rng R → (∀ R', Rng R' → R'.length ≤ n → -1 ≤ en R') → en (R ++ P) ≤ 1 →
    ∃ R', Reach (Canon P) [] R' ∧ R'.Perm R
  | 0, R, h, _, _, _ => by rw [List.length_eq_zero_iff.mp h]; exact ⟨[], .refl _, .refl _⟩
  | n + 1, R, h, hr, hy, he => by
    have h0 : R ≠ [] := fun h1 => by rw [h1] at h; exact absurd h (by simp)
    obtain ⟨r0, h1, h2⟩ := removal_neg R P h0 he (Int.le_trans hP (hy R hr (by omega)))
    obtain ⟨r, h3, h4⟩ := exists_max (dg (R ++ P)) R h0
    have h5 : en (R ++ P) - 1 - dg (R ++ P) r ≤ 1 := by have := h4 r0 h1; omega
    have h6 := List.perm_cons_erase h3
    have h7 : (R.erase r).length = n := by have := h6.length_eq; rw [List.length_cons] at this; omega
    have h8 : (R ++ P).Perm (r :: (R.erase r ++ P)) := h6.append_right P
    have h9 : en (R.erase r ++ P) = en (R ++ P) - 1 - dg (R ++ P) r := by
      have := en_dg r (R.erase r ++ P); rw [← en_perm h8, ← dg_perm h8] at this; omega
    obtain ⟨R', h10, h11⟩ := exists_canon P hP n (R.erase r) h7 (hr.erase r) (fun R' a b => hy R' a (by omega)) (by rw [h9]; exact h5)
    have h12 : (r :: (R' ++ P)).Perm (R ++ P) := ((h11.append_right P).cons r).trans h8.symm
    refine ⟨r :: R', h10.snoc ⟨hr r h3, by rw [en_perm h12]; exact he, fun t ht => ?_⟩, (h11.cons r).trans h6.symm⟩
    rw [dg_perm h12, dg_perm h12]
    exact h4 t (List.mem_of_mem_erase (h11.mem_iff.mp ht))

/-! ### The statements about sets of types -/
/-- three vertices in one gap that cannot be ordered such that all pairs have least cost -/
def Cyc (T : List Nat) : Prop := ∃ a b c, a ∈ T ∧ b ∈ T ∧ c ∈ T ∧ Bef a b ∧ Bef b c ∧ Bef c a
/-- the least possible energy of `n` types, plus 1 -/
def lo (n : Nat) : Nat := bif Nat.ble n 2 then 2 else bif Nat.beq n 3 then 1 else bif Nat.ble n 6 then 0 else bif Nat.ble n 8 then 1 else bif Nat.ble n 11 then 0 else bif Nat.ble n 18 then 1 else bif Nat.beq (Nat.mod n 3) 0 then 1 else 2
/-- the energy is not too small, and four or five types with energy -1 cannot be ordered -/
def C2 (T : List Nat) : Prop := (lo T.length : Int) ≤ en T + 1 ∧ (T.length ≤ 5 → en T ≤ -1 → Cyc T)
theorem C2.perm {T T' : List Nat} (p : T.Perm T') (h : C2 T) : C2 T' := by
  refine ⟨by rw [← p.length_eq, ← en_perm p]; exact h.1, fun h1 h2 => ?_⟩
  obtain ⟨a, b, c, ha, hb, hc, h3⟩ := h.2 (by rw [p.length_eq]; exact h1) (by rw [en_perm p]; exact h2)
  exact ⟨a, b, c, p.mem_iff.mp ha, p.mem_iff.mp hb, p.mem_iff.mp hc, h3⟩
/-- `C2` holds for all sets that contain `P` and have energy at most 1, provided that smaller sets have energy at least -1 -/
def Good2 (P : List Nat) : Prop := ∀ R, Rng R → (∀ R', Rng R' → R'.length ≤ R.length → -1 ≤ en R') → en (R ++ P) ≤ 1 → C2 (R ++ P)
theorem good2_of {P : List Nat} (hP : en P ≤ -1) (h : ∀ R, Reach (Canon P) [] R → C2 (R ++ P)) : Good2 P := by
  intro R h1 h2 h3
  obtain ⟨R', h4, h5⟩ := exists_canon P hP R.length R rfl h1 h2 h3
  exact (h R' h4).perm (h5.append_right P)

/-- a good triple: pairwise cost 0, and total cost at least 3 with every type -/
def Good3 (a b c : Nat) : Prop := D a b = 0 ∧ D a c = 0 ∧ D b c = 0 ∧ ∀ u, u < 4374 → 3 ≤ D a u + D b u + D c u
/-- some elements form a good triple -/
def HasGood (T : List Nat) : Prop := ∃ a b c R, T.Perm (a :: b :: c :: R) ∧ Good3 a b c
/-- some proper subset has negative energy -/
def PNeg (T : List Nat) : Prop := ∃ R U, T.Perm (R ++ U) ∧ R ≠ [] ∧ en U ≤ -1
/-- some subset has negative energy and was treated by the second search -/
def NegC (T : List Nat) : Prop := ∃ R P, T.Perm (R ++ P) ∧ en P ≤ -1 ∧ Good2 P
/-- there is no triple with pairwise cost 0 and total cost 3 with every element -/
def NoTr (T : List Nat) : Prop := ∀ a, a < 4374 → ∀ b, b < 4374 → ∀ c, c < 4374 → D a b = 0 → D a c = 0 → D b c = 0 → ∃ t, t ∈ T ∧ D a t + D b t + D c t ≠ 3
/-- the energy is positive, or it is 0 and the number of elements is divisible by 3 or `NoTr` holds -/
def Fin0 (T : List Nat) : Prop := 1 ≤ en T ∨ (en T = 0 ∧ (T.length % 3 = 0 ∨ (3 ≤ T.length ∧ T.length ≤ 18 ∧ NoTr T)))
/-- the result of the first search for a set with energy at most 1 -/
def C1 (T : List Nat) : Prop := HasGood T ∨ PNeg T ∨ NegC T ∨ Fin0 T
theorem C1.perm {T T' : List Nat} (p : T.Perm T') (h : C1 T) : C1 T' := by
  rcases h with ⟨a, b, c, R, h1, h2⟩ | ⟨R, U, h1, h2⟩ | ⟨R, P, h1, h2⟩ | h
  · exact .inl ⟨a, b, c, R, p.symm.trans h1, h2⟩
  · exact .inr (.inl ⟨R, U, p.symm.trans h1, h2⟩)
  · exact .inr (.inr (.inl ⟨R, P, p.symm.trans h1, h2⟩))
  · refine .inr (.inr (.inr ?_))
    unfold Fin0 at *; rw [← en_perm p, ← p.length_eq]
    rcases h with h | ⟨h, h1 | ⟨h1, h2, h3⟩⟩
    · exact .inl h
    · exact .inr ⟨h, .inl h1⟩
    · refine .inr ⟨h, .inr ⟨h1, h2, fun a ha b hb c hc x y z => ?_⟩⟩
      obtain ⟨t, h4, h5⟩ := h3 a ha b hb c hc x y z
      exact ⟨t, p.mem_iff.mp h4, h5⟩

/-! ### The induction -/
/-- the energy after a good triple is added -/
theorem good_energy {a b c : Nat} (h : Good3 a b c) (R : List Nat) : en (a :: b :: c :: R) = en R + lsum (fun u => ((D a u + D b u + D c u : Nat) : Int) - 3) R := by
  have e : lsum (fun u => ((D a u + D b u + D c u : Nat) : Int) - 3) R = lsum (Fd a) R + lsum (Fd b) R + lsum (Fd c) R := by
    rw [← lsum_add, ← lsum_add]
    apply lsum_ext; intro u; unfold Fd; omega
  have h1 : Fd a b = -1 := by unfold Fd; rw [h.1]; rfl
  have h2 : Fd a c = -1 := by unfold Fd; rw [h.2.1]; rfl
  have h3 : Fd b c = -1 := by unfold Fd; rw [h.2.2.1]; rfl
  rw [en_cons, en_cons, en_cons, e]; simp only [lsum]; omega
theorem lsum_nonneg {F : Nat → Int} : ∀ {L : List Nat}, (∀ a, a ∈ L → 0 ≤ F a) → 0 ≤ lsum F L
  | [], _ => Int.le_refl _
  | a :: L, h => Int.add_nonneg (h a (by simp)) (lsum_nonneg fun b hb => h b (by simp [hb]))
theorem lsum_pos {F : Nat → Int} : ∀ {L : List Nat}, (∀ a, a ∈ L → 0 ≤ F a) → (∃ a, a ∈ L ∧ 1 ≤ F a) → 1 ≤ lsum F L
  | [], _, h => by obtain ⟨a, ha, _⟩ := h; exact absurd ha (by simp)
  | a :: L, h, ⟨b, hb, h1⟩ => by
    have h2 := lsum_nonneg (L := L) fun b hb => h b (by simp [hb])
    have h3 := h a (by simp)
    show 1 ≤ F a + lsum F L
    rcases List.mem_cons.mp hb with e | e
    · rw [e] at h1; omega
    · have := lsum_pos (L := L) (fun b hb => h b (by simp [hb])) ⟨b, e, h1⟩; omega

/-- the statement of the induction -/
def Claim (T : List Nat) : Prop := (NegC T ∧ C2 T) ∨ Fin0 T
theorem Claim.lo {T : List Nat} (h : Claim T) (h0 : T ≠ []) : (lo T.length : Int) ≤ en T + 1 := by
  rcases h with h | h | ⟨h, h1 | ⟨h1, h2, _⟩⟩
  · exact h.2.1
  · have : ∀ n, Exact.lo n ≤ 2 := by
      intro n; unfold Exact.lo
      cases Nat.ble n 2 <;> cases Nat.beq n 3 <;> cases Nat.ble n 6 <;> cases Nat.ble n 8 <;> cases Nat.ble n 11 <;> cases Nat.ble n 18 <;> cases Nat.beq (Nat.mod n 3) 0 <;> decide
    have := this T.length; omega
  · have : ∀ n, n % 3 = 0 → 1 ≤ n → Exact.lo n ≤ 1 := by
      intro n h2 h3
      rcases Nat.lt_or_ge n 19 with h4 | h4
      · have : ∀ n, n < 19 → n % 3 = 0 → 1 ≤ n → Exact.lo n ≤ 1 := by decide
        exact this n h4 h2 h3
      · unfold Exact.lo
        rw [Check.ble_eq, Check.beq_eq, Check.ble_eq, Check.ble_eq, Check.ble_eq, Check.ble_eq, Check.beq_eq]
        rw [decide_eq_false (by omega), decide_eq_false (by omega), decide_eq_false (by omega), decide_eq_false (by omega), decide_eq_false (by omega), decide_eq_false (by omega), decide_eq_true (by exact h2)]
        decide
    have := this T.length h1 (List.length_pos_iff.mpr h0); omega
  · have : ∀ n, n < 19 → 3 ≤ n → Exact.lo n ≤ 1 := by decide
    have := this T.length (by omega) h1; omega
theorem Claim.ge {T : List Nat} (h : Claim T) : -1 ≤ en T := by
  by_cases h0 : T = []
  · rw [h0, en_nil]; decide
  · have := h.lo h0; omega

/-- The hypothesis is the result of the first search, `C1`, for all sets that arise from a single element. -/
theorem induct (H : ∀ x, x < 4374 → Cov C1 [x]) : ∀ (n : Nat) (T : List Nat), T.length = n → Rng T → Claim T := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro T hn hr
    by_cases h0 : 1 ≤ en T
    · exact .inr (.inl h0)
    cases n with
    | zero => rw [List.length_eq_zero_iff.mp hn]; exact .inr (.inr ⟨rfl, .inl rfl⟩)
    | succ n =>
      -- sets that contain a set with negative energy from the first search
      have neg : NegC T → Claim T := by
        intro h
        obtain ⟨R, P, h1, h2, h3⟩ := id h
        have hr' := hr.perm h1
        have hl := h1.length_eq
        rw [List.length_append] at hl
        have hP : P ≠ [] := fun e => by rw [e, en_nil] at h2; omega
        have hP' := List.length_pos_iff.mpr hP
        refine .inl ⟨h, (h3 R hr'.left (fun R' h4 h5 => ?_) (by rw [← en_perm h1]; omega)).perm h1.symm⟩
        exact (ih R'.length (by omega) R' rfl h4).ge
      obtain ⟨x, T', h1, h2, h3⟩ := exists_reach n T hn hr (by omega)
      rcases (H x h1 T' h2).perm h3 with ⟨a, b, c, R, h4, h5⟩ | ⟨R, U, h4, h5, h6⟩ | h4 | h4
      · -- a good triple
        have hr' := hr.perm h4
        have hR : Rng R := hr'.tail.tail.tail
        have hl := h4.length_eq
        simp only [List.length_cons] at hl
        have e := good_energy h5 R
        rw [← en_perm h4] at e
        have p1 : ∀ u, u ∈ R → 0 ≤ ((D a u + D b u + D c u : Nat) : Int) - 3 := fun u hu => by have := h5.2.2.2 u (hR u hu); omega
        have p2 := lsum_nonneg p1
        rcases ih R.length (by omega) R rfl hR with ⟨⟨R', P, h6, h7⟩, -⟩ | h6 | ⟨h6, h7 | ⟨h7, h8, h9⟩⟩
        · exact neg ⟨a :: b :: c :: R', P, h4.trans (((h6.cons c).cons b).cons a), h7⟩
        · omega
        · exact .inr (.inr ⟨by omega, .inl (by omega)⟩)
        · obtain ⟨t, h10, h11⟩ := h9 a (hr' a (by simp)) b (hr' b (by simp)) c (hr' c (by simp)) h5.1 h5.2.1 h5.2.2.1
          have := lsum_pos p1 ⟨t, h10, by have := h5.2.2.2 t (hR t h10); omega⟩
          omega
      · -- a proper subset with negative energy
        have hr' := hr.perm h4
        have hl := h4.length_eq
        rw [List.length_append] at hl
        have hR' := List.length_pos_iff.mpr h5
        rcases ih U.length (by omega) U rfl hr'.right with ⟨⟨R', P, h7, h8⟩, -⟩ | h7 | ⟨h7, -⟩
        · refine neg ⟨R ++ R', P, ?_, h8⟩
          rw [List.append_assoc]; exact h4.trans (h7.append_left R)
        · omega
        · omega
      · exact neg h4
      · exact .inr h4
end BookCrossing.K6.Exact
