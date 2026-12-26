import BookCrossing.Finite.Sound
/-! Least cost of sets of 7 and of 8 types. -/
namespace BookCrossing.Finite
open BookCrossing.K6.Exact (pk pk_congr pk_add)

/-- What the search shows for a set `S`; `Ks` are the bounds for the cost in the next steps. After the last step the cost is at least `lo`, and at least `hi` with one more element. -/
def V (A : Mat) (lo hi : Nat) : List Nat → List Nat → Prop
  | [], S => lo ≤ cost A.D S ∧ ∀ t, t < A.N → hi ≤ cost A.D (t :: S)
  | k :: Ks, S => ∀ t, t < A.N → Canon A.D S t → cost A.D (t :: S) ≤ k → V A lo hi Ks (t :: S)

/-- the numbers of the search belong to the set `S` -/
structure St (A : Mat) (S : List Nat) (c v u d : Nat) : Prop where
  c : c = cost A.D S
  v : v = pk A.N (cs A.D S)
  u : ∃ F, u = pk A.N F ∧ (∀ i, i < A.N → F i < 256) ∧ ∀ t, t < A.N → Canon A.D S t → d ≤ F t
  d : d ≤ 256
/-- `B` marks elements of `S` -/
def Mk (A : Mat) (S : List Nat) (B : Nat) : Prop := ∃ F, B = pk A.N F ∧ ∀ y, y < A.N → F y = 0 ∨ (F y = 256 ∧ y ∈ S)

section
variable {A : Mat} {w O H M E : Nat} (P : Par A w O H M E)
include P
theorem cs_small {S : List Nat} (h : S.length ≤ 7) (t : Nat) : cs A.D S t < 256 := by have := cs_le P.le t S; omega
theorem mark_next {S : List Nat} {c v u d k : Nat} (hS : St A S c v u d) (hl : S.length ≤ 6) (hk : k ≤ 255) {t : Nat} (ht : t < A.N) (hc : Canon A.D S t) (h : cost A.D (t :: S) ≤ k) :
    mark (next O H k c v u d) t = true := by
  obtain ⟨F, h1, h2, h3⟩ := hS.u
  unfold next
  rw [mark_land, mark_geq P h1 h2 hS.d ht, show Nat.sub k c = k - c from rfl, mark_leq P hS.v (fun i _ => cs_small P (by omega) i) (b := k - c) (by omega) ht, decide_eq_true (h3 t ht hc)]
  simp only [cost] at h
  rw [decide_eq_true (by have := hS.c; omega)]; rfl
omit P in
theorem bit_pk {n t : Nat} (ht : t < n) : bit t = pk n fun i => if i = t then 256 else 0 := by
  rw [pk_one ht]
  show 2 ^ (9 * t + 8) = _
  rw [Nat.pow_add]
theorem child_step {S : List Nat} {c v u d B t : Nat} {ih : Nat → Nat → Nat → Nat → Nat → Bool} (hS : St A S c v u d) (hB : Mk A S B) (hl : S.length ≤ 6) (ht : t < A.N) (hc : Canon A.D S t)
    (h : child w O M A.R E ih c v B (bit t) t = true) :
    ∃ c' v' u' d' B', ih c' v' u' d' B' = true ∧ St A (t :: S) c' v' u' d' ∧ Mk A (t :: S) B' := by
  unfold child at h
  rw [force_eq, force_eq, im_eq, force_eq, dg_eq hS.v (fun i _ => Nat.lt_trans (cs_small P (by omega) i) (by decide)) ht, row_eq P ht] at h
  have hv : Nat.add v (pk A.N (A.D t)) = pk A.N (cs A.D (t :: S)) := by
    show v + pk A.N (A.D t) = _
    rw [hS.v, ← pk_add]; exact pk_congr fun i _ => by simp only [cs]; omega
  obtain ⟨G, h1, h2⟩ := hB
  rw [h1, canon_complete P hl ht hv h2 hc] at h
  refine ⟨_, _, _, _, _, h, ⟨?_, hv, ⟨cs A.D S, hS.v, fun i _ => cs_small P (by omega) i, fun t' _ hc' => ?_⟩, ?_⟩, fun y => G y ||| (if y = t then 256 else 0), ?_, fun y hy => ?_⟩
  · show c + cs A.D S t = _
    simp only [cost]; have := hS.c; omega
  · have h3 := hc' t (by simp)
    simp only [cs] at h3
    have h4 := P.sym t t'
    omega
  · exact Nat.le_of_lt (cs_small P (by omega) t)
  · show pk A.N G ||| bit t = _
    rw [bit_pk ht]
    exact pk_or (fun i hi => by rcases h2 i hi with e | ⟨e, _⟩ <;> rw [e] <;> decide) fun i _ => by split <;> decide
  · show G y ||| (if y = t then 256 else 0) = 0 ∨ (G y ||| (if y = t then 256 else 0) = 256 ∧ y ∈ t :: S)
    by_cases e : y = t
    · right
      rw [ite_eq_left e]
      refine ⟨?_, by rw [e]; simp⟩
      rcases h2 y hy with e' | ⟨e', _⟩ <;> rw [e'] <;> decide
    · rw [ite_eq_right e, Nat.or_zero]
      rcases h2 y hy with e' | ⟨e', h5⟩
      · exact .inl e'
      · exact .inr ⟨e', List.mem_cons_of_mem _ h5⟩

theorem dfs_sound {p TB lo hi k : Nat} (hhi : hi ≤ 256) (hk : k ≤ 255) : ∀ (Ks S : List Nat) (c v u d B : Nat), (∀ x, x ∈ Ks → x ≤ 255) → S.length + Ks.length ≤ 6 → St A S c v u d → Mk A S B →
    dfs w p TB O H M A.R E lo hi k Ks c v u d B = true → V A lo hi (Ks ++ [k]) S
  | [], S, c, v, u, d, B, _, hl, hS, _, h => by
    intro t ht hc hle
    simp only [List.length_nil, Nat.add_zero] at hl
    have h : last w p TB O H M A.R lo hi k c v u d = true := h
    have h1 := loop_sound _ _ h t (mark_next P hS hl hk ht hc hle)
    rw [force_eq, dg_eq hS.v (fun i _ => Nat.lt_trans (cs_small P (by omega) i) (by decide)) ht, row_eq P ht] at h1
    have hv : Nat.add v (pk A.N (A.D t)) = pk A.N (cs A.D (t :: S)) := by
      show v + pk A.N (A.D t) = _
      rw [hS.v, ← pk_add]; exact pk_congr fun i _ => by simp only [cs]; omega
    have h2 := leaf_sound P hv (fun i _ => cs_small P (by simp only [List.length_cons]; omega) i) hhi h1
    have h3 : Nat.add c (cs A.D S t) = cost A.D (t :: S) := by show c + cs A.D S t = _; simp only [cost]; have := hS.c; omega
    rw [h3] at h2
    exact ⟨h2.1, fun t' ht' => h2.2 t' ht'⟩
  | k' :: Ks, S, c, v, u, d, B, hKs, hl, hS, hB, h => by
    intro t ht hc hle
    simp only [List.length_cons] at hl
    have h : loop p TB (child w O M A.R E (dfs w p TB O H M A.R E lo hi k Ks) c v B) (Nat.succ w) (next O H k' c v u d) = true := h
    have h1 := loop_sound _ _ h t (mark_next P hS (by omega) (hKs k' (by simp)) ht hc hle)
    obtain ⟨c', v', u', d', B', h2, h3, h4⟩ := child_step P hS hB (by omega) ht hc h1
    exact dfs_sound hhi hk Ks (t :: S) c' v' u' d' B' (fun x hx => hKs x (by simp [hx])) (by simp only [List.length_cons]; omega) h3 h4 h2

theorem part_sound {p TB lo hi k k' : Nat} {Ks : List Nat} (hhi : hi ≤ 256) (hk : k ≤ 255) (hk' : k' ≤ 255) (hKs : ∀ x, x ∈ Ks → x ≤ 255) (hl : Ks.length ≤ 4) {s a b : Nat} (hs : s < A.N)
    (h : part w p TB O H M A.R E lo hi k k' Ks s a b = true) {t : Nat} (ht : t < A.N) (ha : a ≤ t) (hb : t < b) (hc : Canon A.D [s] t) (hle : cost A.D [t, s] ≤ k') : V A lo hi (Ks ++ [k]) [t, s] := by
  unfold part at h
  rw [force_eq, row_eq P hs] at h
  have hS : St A [s] 0 (pk A.N (A.D s)) 0 0 :=
    ⟨rfl, pk_congr fun i _ => by simp only [cs, Nat.add_zero], ⟨fun _ => 0, (pk_zeros A.N).symm, fun _ _ => by show 0 < 256; decide, fun _ _ _ => Nat.zero_le _⟩, Nat.zero_le _⟩
  have hB : Mk A [s] (bit s) := ⟨_, bit_pk hs, fun y _ => by
    by_cases e : y = s
    · right; rw [ite_eq_left e, e]; simp
    · left; exact ite_eq_right e⟩
  have hr : mark (range H a b) t = true := by
    unfold range
    rw [mark_land, mark_H P ht, mark_xor]
    show (true && ((2 ^ (9 * b) - 1).testBit (9 * t + 8) ^^ (2 ^ (9 * a) - 1).testBit (9 * t + 8))) = true
    rw [Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one, decide_eq_true (by omega), decide_eq_false (by omega)]; rfl
  have h1 := loop_sound _ _ h t (by rw [mark_land, hr, mark_next P hS (by simp) hk' ht hc hle]; rfl)
  obtain ⟨c', v', u', d', B', h2, h3, h4⟩ := child_step P hS hB (by simp) ht hc h1
  exact dfs_sound P hhi hk Ks [t, s] c' v' u' d' B' hKs (by simp only [List.length_cons, List.length_nil]; omega) h3 h4 h2
end

theorem parts_mem {w p TB O H M R E lo hi k k' : Nat} {Ks : List Nat} : ∀ {L : List (Nat × Nat × Nat)}, parts w p TB O H M R E lo hi k k' Ks L = true → ∀ x, x ∈ L → part w p TB O H M R E lo hi k k' Ks x.1 x.2.1 x.2.2 = true
  | [], _, x, hx => absurd hx (by simp)
  | y :: L, h, x, hx => by
    have h : an (part w p TB O H M R E lo hi k k' Ks y.1 y.2.1 y.2.2) (parts w p TB O H M R E lo hi k k' Ks L) = true := h
    rw [an_eq, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with e | e
    · rw [e]; exact h.1
    · exact parts_mem h.2 x e
theorem parts_app {w p TB O H M R E lo hi k k' : Nat} {Ks : List Nat} {L L' : List (Nat × Nat × Nat)} (h : parts w p TB O H M R E lo hi k k' Ks L = true) (h' : parts w p TB O H M R E lo hi k k' Ks L' = true) :
    parts w p TB O H M R E lo hi k k' Ks (L ++ L') = true := by
  induction L with
  | nil => exact h'
  | cons x L ih =>
    have h : an (part w p TB O H M R E lo hi k k' Ks x.1 x.2.1 x.2.2) (parts w p TB O H M R E lo hi k k' Ks L) = true := h
    show an (part w p TB O H M R E lo hi k k' Ks x.1 x.2.1 x.2.2) (parts w p TB O H M R E lo hi k k' Ks (L ++ L')) = true
    rw [an_eq, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ih h.2⟩
theorem cover_spec {N : Nat} {L : List (Nat × Nat × Nat)} (h : cover N L = true) {s t : Nat} (hs : s < N) (ht : t < N) : ∃ x, x ∈ L ∧ x.1 = s ∧ x.2.1 ≤ t ∧ t < x.2.2 := by
  unfold cover at h
  rw [List.all_eq_true] at h
  have h1 := h s (List.mem_range.mpr hs)
  rw [List.all_eq_true] at h1
  have h2 := h1 t (List.mem_range.mpr ht)
  rw [List.any_eq_true] at h2
  obtain ⟨x, hx, h3⟩ := h2
  rw [Bool.and_eq_true, Bool.and_eq_true] at h3
  exact ⟨x, hx, beq_true h3.1, ble_true h3.2.1, ble_true h3.2.2⟩

/-- the number with the digits `F 0, ..., F (n - 1)`, for the kernel -/
def pkE (F : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => pkE F n + 2 ^ (9 * n) * F n
theorem pkE_eq (F : Nat → Nat) : ∀ n, pkE F n = pk n F
  | 0 => (BookCrossing.K6.Exact.pk_nil F).symm
  | n + 1 => by rw [BookCrossing.K6.Exact.pk_succ, ← pkE_eq F n]; rfl
/-- test of the numbers used by the search -/
def parCheck (A : Mat) (w O H M E : Nat) : Bool :=
  A.check && (Nat.beq w (9 * A.N) && (Nat.beq O (pkE (fun _ => 1) A.N) && (Nat.beq H (pkE (fun _ => 256) A.N) && (Nat.beq M (2 ^ (9 * A.N) - 1) && Nat.beq E (pkE (fun y => 255 + A.D y y) A.N)))))
theorem par_of {A : Mat} {w O H M E : Nat} (h : parCheck A w O H M E = true) : Par A w O H M E := by
  unfold parCheck at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  have hA := Mat.check_spec h0
  exact ⟨hA.1, hA.2, beq_true h1, (beq_true h2).trans (pkE_eq _ _), (beq_true h3).trans (pkE_eq _ _), beq_true h4, (beq_true h5).trans (pkE_eq _ _)⟩

/-! ### Every set of small cost is reached -/
/-- up to the order, every set of `j` types with cost at most `k` was treated -/
def Reach (A : Mat) (lo hi j k : Nat) (Ks : List Nat) : Prop := ∀ T : List Nat, T.length = j → (∀ x, x ∈ T → x < A.N) → cost A.D T ≤ k → ∃ S, T.Perm S ∧ V A lo hi Ks S
theorem Reach.step {A : Mat} (sym : ∀ i j, A.D i j = A.D j i) {lo hi i k k' : Nat} {Ks : List Nat} (h : Reach A lo hi (i + 1) k (k' :: Ks)) (hk : i * k' < (i + 2) * (k + 1)) : Reach A lo hi (i + 2) k' Ks := by
  intro T hT hN hc
  obtain ⟨x, S0, p, h1, h2⟩ := remove sym (T := T) (by intro e; rw [e] at hT; simp at hT) hN
  have hl := p.length_eq
  rw [hT, List.length_cons] at hl
  rw [hT] at h2
  have h3 : (i + 2) * cost A.D S0 ≤ i * cost A.D T := by rw [Nat.add_mul i 2 (cost A.D T)] at h2; omega
  have h4 : i * cost A.D T ≤ i * k' := Nat.mul_le_mul_left i hc
  have h5 : cost A.D S0 ≤ k := Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (a := i + 2) (by show (i + 2) * cost A.D S0 < (i + 2) * (k + 1); omega))
  obtain ⟨S, q, h6⟩ := h S0 (by omega) (fun y hy => hN y (p.mem_iff.mpr (List.mem_cons_of_mem _ hy))) h5
  have p' : T.Perm (x :: S) := p.trans (q.cons x)
  exact ⟨x :: S, p', h6 x (hN x (p.mem_iff.mpr (by simp))) (h1.perm q) (by rw [← cost_perm sym p']; exact hc)⟩

/-- the least cost of 7 types is 45, the least cost of 8 types is 63 -/
theorem min_costs {A : Mat} {w O H M E p TB : Nat} (P : Par A w O H M E) {L : List (Nat × Nat × Nat)} (hL : ∀ x, x ∈ L → part w p TB O H M A.R E 45 63 46 2 [6, 12, 21, 32] x.1 x.2.1 x.2.2 = true) (hc : cover A.N L = true) :
    (∀ T : List Nat, T.length = 7 → (∀ x, x ∈ T → x < A.N) → 45 ≤ cost A.D T) ∧ ∀ T : List Nat, T.length = 8 → (∀ x, x ∈ T → x < A.N) → 63 ≤ cost A.D T := by
  have r1 : Reach A 45 63 1 0 [2, 6, 12, 21, 32, 46] := by
    intro T hT hN _
    match T, hT with
    | [s], _ =>
      refine ⟨[s], .refl _, fun t ht hc' hle => ?_⟩
      have hs := hN s (by simp)
      obtain ⟨x, h1, h2, h3, h4⟩ := cover_spec hc hs ht
      have h5 := hL x h1
      rw [h2] at h5
      exact part_sound P (by decide) (by decide) (by decide) (by decide) (by decide) hs h5 ht h3 h4 hc' hle
  have r7 : Reach A 45 63 7 46 [] :=
    ((((((r1.step P.sym (by decide)).step P.sym (by decide)).step P.sym (by decide)).step P.sym (by decide)).step P.sym (by decide)).step P.sym (by decide))
  constructor
  · intro T hT hN
    rcases Nat.lt_or_ge 46 (cost A.D T) with h | h
    · omega
    · obtain ⟨S, q, h1⟩ := r7 T hT hN h
      rw [cost_perm P.sym q]; exact h1.1
  · intro T hT hN
    obtain ⟨x, S0, q, h1, h2⟩ := remove P.sym (T := T) (by intro e; rw [e] at hT; simp at hT) hN
    have hl := q.length_eq
    rw [hT, List.length_cons] at hl
    rw [hT] at h2
    rcases Nat.lt_or_ge 46 (cost A.D S0) with h | h
    · omega
    · obtain ⟨S, q', h3⟩ := r7 S0 (by omega) (fun y hy => hN y (q.mem_iff.mpr (List.mem_cons_of_mem _ hy))) h
      rw [cost_perm P.sym (q.trans (q'.cons x))]
      exact h3.2 x (hN x (q.mem_iff.mpr (by simp)))
end BookCrossing.Finite
