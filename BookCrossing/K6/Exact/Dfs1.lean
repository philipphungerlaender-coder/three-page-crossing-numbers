import BookCrossing.K6.Exact.First
/-! The first search is correct: if it is successful, every set that arises from the first element has the property `C1`. -/
namespace BookCrossing.K6.Exact
set_option exponentiation.threshold 40000
open BookCrossing
attribute [local irreducible] loop

theorem isLeaf_sound {S : List Nat} : ∀ {LV : List (Nat × List Nat)}, isLeaf LV S = true → ∃ P, P ∈ LV.map Prod.snd ∧ S.Perm P := by
  intro LV h
  have h' : List.rec (motive := fun _ => Bool) false (fun P _ ih => oo (an (Nat.beq P.1 (sum S)) (S.isPerm P.2)) ih) LV = true := by
    have : force (sum S) (fun x => List.rec (motive := fun _ => Bool) false (fun P _ ih => oo (an (Nat.beq P.1 x) (S.isPerm P.2)) ih) LV) = true := h
    rw [force_eq] at this; exact this
  clear h
  induction LV with
  | nil => exact absurd h' (by simp)
  | cons P LV ih =>
    simp only [oo_eq, an_eq, Bool.or_eq_true, Bool.and_eq_true] at h'
    rcases h' with ⟨_, h1⟩ | h1
    · exact ⟨P.2, by simp, List.isPerm_iff.mp h1⟩
    · obtain ⟨Q, h2, h3⟩ := ih h1
      exact ⟨Q, by rw [List.map_cons]; exact List.mem_cons_of_mem _ h2, h3⟩

theorem HasGood.sup {S : List Nat} (L : List Nat) : HasGood S → HasGood (L ++ S)
  | ⟨a, b, c, R, h1, h2⟩ => ⟨a, b, c, L ++ R, (h1.append_left L).trans (List.perm_iff_count.mpr fun u => by simp only [List.count_append, List.count_cons]; omega), h2⟩
theorem NegC.sup {S : List Nat} (L : List Nat) : NegC S → NegC (L ++ S)
  | ⟨R, P, h1, h2⟩ => ⟨L ++ R, P, by rw [List.append_assoc]; exact h1.append_left L, h2⟩
theorem cov_good {S : List Nat} (h : HasGood S) : Cov C1 S := fun T hT => by obtain ⟨L, rfl⟩ := reach_sup hT; exact .inl (h.sup L)
theorem cov_pneg {S : List Nat} (h : PNeg S) : Cov C1 S := fun T hT => by obtain ⟨L, rfl⟩ := reach_sup hT; exact .inr (.inl (h.sup L))
theorem cov_negC {S : List Nat} (h : NegC S) : Cov C1 S := fun T hT => by obtain ⟨L, rfl⟩ := reach_sup hT; exact .inr (.inr (.inl (h.sup L)))

theorem zero_sound {S : List Nat} {g j : Nat} (hS : St S g (j + 1) 1) (h : zero j S g = true) : Fin0 S := by
  unfold zero at h
  rw [an_eq, an_eq, oo_eq, Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨h1, h2, h3⟩ := h
  have h1 := ble_true h1; have h2 := ble_true h2
  have he : Exact.en S = 0 := by have := hS.en; omega
  have hl := hS.len
  refine .inr ⟨he, ?_⟩
  rcases h3 with h3 | h3
  · have h4 : j % 3 = 2 := beq_true h3
    exact .inl (by omega)
  · exact .inr ⟨by omega, by omega, noTriple_sound hS (by omega) h3⟩

/-- the types that are not marked in `acc` were already treated as next element -/
def Inv (S : List Nat) (acc : Nat) : Prop := ∀ t, t < 4374 → mark acc t = false → Cov C1 (t :: S)
/-- what the recursive call has to give -/
def RecOk (ih : Rec) (n : Nat) : Prop := ∀ (S : List Nat) (g j e W acc : Nat), St S g j e → j + n ≤ 17 → 1 ≤ j → W < 2 ^ (9 * 4374) → acc < 2 ^ (9 * 4374) →
  (∀ t, t < 4374 → (mark W t = true ↔ mark acc t = true ∧ Low S t)) → Inv S acc → ih S g j e W acc = true → ∀ s, Low S s → Cov C1 (s :: S)

/-- one step is correct -/
theorem child_sound {LV : List (Nat × List Nat)} (hLV : ∀ P, P ∈ LV.map Prod.snd → Rng P → P.length ≤ 17 → en P = -1 → Good2 P) {ih : Rec} {n : Nat} (hi : RecOk ih n) {ph : Bool} {S : List Nat} {g j e s acc : Nat}
    (hS : St S g j e) (hn : j + 1 + n ≤ 17) (hacc : acc < 2 ^ (9 * 4374)) (hI : Inv S acc) (hs : Low S s) (hp : ph = true → Cov C1 [s]) (h : child LV ih ph S g j e s acc = true) : Cov C1 (s :: S) := by
  have h0 := hs.1
  have hlen := hS.len
  unfold child at h
  rw [force_eq, an_eq, oo_eq, an_eq, force_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_true, hS.sum.dig h0] at h
  obtain ⟨h1, h2⟩ := h
  have h1 : j ≤ e + 1 + cs S s := ble_true h1
  have hS' : St (s :: S) (Nat.add g (row s)) (j + 1) (e + 1 + cs S s - j) := hS.step h0 (fun u _ => small (by rw [List.length_cons]; omega) u) h1
  have hle := (hS.lo h0).mp hs
  rcases h2 with ⟨h2, h3⟩ | h2
  · -- the new element as first element
    have := rer_sound C1.perm 20 S [] [s] (row s) 1 2 ⟨fun t ht => by rw [List.mem_singleton.mp ht]; exact h0, rfl, sum_one h0, by rw [en_single]; rfl⟩ hS.rng (fun _ h => absurd h (by simp))
      (by simp only [List.length_cons, List.length_nil]; omega) h3 (hp h2)
    exact this.perm C1.perm (List.perm_iff_count.mpr fun a => by simp only [List.nil_append, List.count_append, List.count_cons, List.count_nil]; omega)
  · generalize he : e + 1 + cs S s - j = e' at hS'
    have h2 : step2 LV ih S j e s acc e' (Nat.add g (row s)) = true := by rw [← he]; exact h2
    generalize Nat.add g (row s) = g' at hS' h2
    unfold step2 at h2
    rw [force_eq] at h2
    unfold step3 step4 at h2
    have hM : ∀ t, t < 4374 → mark (big g' (Nat.sub (Nat.add j 2) e')) t = decide (j + 2 - e' < cs (s :: S) t) := fun t ht => hS'.sum.big ht _
    have hMl : big g' (Nat.sub (Nat.add j 2) e') < 2 ^ (9 * 4374) := Nat.and_lt_two_pow _ HI_lt
    generalize big g' (Nat.sub (Nat.add j 2) e') = M at h2 hM hMl
    have hWl : Nat.xor acc (Nat.land acc M) < 2 ^ (9 * 4374) := Nat.xor_lt_two_pow hacc (Nat.and_lt_two_pow _ hMl)
    have hW : ∀ t, mark (Nat.xor acc (Nat.land acc M)) t = (mark acc t && !mark M t) := by
      intro t; rw [mk_xor, mk_land]; cases mark acc t <;> cases mark M t <;> rfl
    generalize Nat.xor acc (Nat.land acc M) = W at h2 hW hWl
    -- a type that may be added now is not marked in `M`
    have hlo : ∀ t, Low (s :: S) t → mark M t = false := by
      intro t ht
      have := (hS'.lo ht.1).mp ht
      rw [hM t ht.1]; exact decide_eq_false (by omega)
    -- types that were treated before stay treated
    have old : ∀ t, Low (s :: S) t → mark acc t = false → Cov C1 (t :: s :: S) := by
      intro t ht h3
      refine Cov.perm C1.perm ((hI t ht.1 h3).step (s := s) ⟨h0, ?_⟩) (.swap _ _ _)
      rw [en_perm (.swap t s S)]; exact ht.2
    rw [oo_eq, oo_eq, oo_eq, an_eq, an_eq, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h2
    rcases h2 with ⟨h3, h4⟩ | h3 | ⟨h3, h4⟩ | h3
    · -- nothing can be added
      have h3 := beq_true h3; have h4 := beq_true h4
      refine .intro (.inr (.inr (.inr (.inl ?_)))) fun t ht => old t ht ?_
      · have := hS'.en; omega
      · have h5 := hW t
        rw [h3, mk_zero, hlo t ht] at h5
        cases h6 : mark acc t
        · rfl
        · rw [h6] at h5; exact absurd h5 (by decide)
    · exact cov_good (hasGood_of h0 hS.rng h3)
    · obtain ⟨t, h5, h6⟩ := anyDeg_sound hS.rng h4
      have h3 := ble_true h3
      have h7 : t ∈ s :: S := List.mem_cons_of_mem _ h5
      rw [hS'.sum.dig (hS.rng t h5)] at h6
      have h8 := dg_cs (s :: S) t
      have h9 := hS'.en
      rw [List.length_cons] at h8
      have h10 : Nat.sub (Nat.add e' j) 1 = e' + j - 1 := rfl
      rw [h10] at h6
      exact cov_pneg (pneg_of h7 (by omega))
    · unfold step5 at h3
      cases c : Nat.beq e' 0
      · rw [c] at h3
        have h3 : step6 ih j e' g' W (s :: S) (Nat.lor acc M) = true := h3
        unfold step6 at h3
        rw [oo_eq, an_eq, an_eq, an_eq, oo_eq, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true] at h3
        rcases h3 with ⟨h4, _, h5⟩ | ⟨h4, h5⟩
        · rw [beq_true h4] at hS'
          exact cov_pneg (gre_sound 20 (s :: S) g' (j + 1) 1 hS' h5)
        have h6 : ∀ t, Low (s :: S) t → Cov C1 (t :: s :: S) := by
          refine hi (s :: S) g' (j + 1) e' W (Nat.lor acc M) hS' hn (by omega) hWl (Nat.or_lt_two_pow hacc hMl) (fun t ht => ?_) (fun t ht h7 => ?_) h5
          · rw [hW, mk_lor, hS'.lo ht, hM t ht]
            have := hS'.en; have := hS'.len
            by_cases h7 : j + 2 - e' < cs (s :: S) t
            · rw [decide_eq_true h7]
              constructor
              · intro h8; rw [Bool.not_true, Bool.and_false] at h8; exact absurd h8 (by decide)
              · intro h8; omega
            · rw [decide_eq_false h7]
              constructor
              · intro h8; rw [Bool.not_false, Bool.and_true] at h8; rw [h8]; exact ⟨rfl, by omega⟩
              · intro h8; rw [Bool.or_false] at h8; rw [h8.1]; rfl
          · rw [mk_lor, Bool.or_eq_false_iff] at h7
            have h8 := h7.2
            rw [hM t ht] at h8
            have h9 := of_decide_eq_false h8
            exact old t ((hS'.lo ht).mpr (by omega)) h7.1
        rcases h4 with h4 | h4
        · have h4 := beq_true h4
          refine .intro (.inr (.inr (.inr (.inl ?_)))) h6
          have := hS'.en; omega
        · have h7 : e' ≠ 0 := fun h => by rw [h] at c; exact absurd c (by decide)
          by_cases h8 : e' = 2
          · refine .intro (.inr (.inr (.inr (.inl ?_)))) h6
            have := hS'.en; omega
          · have h9 : e' = 1 := by omega
            rw [h9] at hS'
            exact .intro (.inr (.inr (.inr (zero_sound hS' h4)))) h6
      · rw [c] at h3
        have h3 : isLeaf LV (s :: S) = true := h3
        have c := beq_true c
        obtain ⟨P, h4, h5⟩ := isLeaf_sound h3
        have h6 : Exact.en (s :: S) = -1 := by have := hS'.en; omega
        rw [en_perm h5] at h6
        have h7 := h5.length_eq
        rw [hS'.len] at h7
        exact cov_negC ⟨[], P, h5, by omega, hLV P h4 (hS'.rng.perm h5) (by omega) h6⟩

theorem dfs1_succ (LV : List (Nat × List Nat)) (F0 n : Nat) (S : List Nat) (g j e W acc : Nat) : dfs1 LV F0 (n + 1) S g j e W acc =
    (loop (fun s acc => child LV (dfs1 LV F0 n) true S g j e s acc) 4375 (Nat.land W F0) acc &&
     loop (fun s acc => child LV (dfs1 LV F0 n) false S g j e s acc) 4375 (Nat.xor W (Nat.land W F0)) (Nat.xor acc (Nat.land W F0))) := by
  show an _ _ = _
  rw [an_eq]; rfl
theorem inv_step {S : List Nat} {s acc : Nat} (hI : Inv S acc) (h : Cov C1 (s :: S)) : Inv S (Nat.xor acc (bit s)) := by
  intro t ht h1
  rw [mk_xor, mk_bit] at h1
  by_cases c : s = t
  · rw [← c]; exact h
  · rw [decide_eq_false c, Bool.xor_false] at h1; exact hI t ht h1
theorem bit_lt {s : Nat} (hs : s < 4374) : bit s < 2 ^ (9 * 4374) := by
  unfold bit; rw [n_pow, n_add, n_mul]; exact Nat.pow_lt_pow_right (by decide) (by omega)
/-- the recursion is correct -/
theorem dfs1_sound {LV : List (Nat × List Nat)} (hLV : ∀ P, P ∈ LV.map Prod.snd → Rng P → P.length ≤ 17 → en P = -1 → Good2 P) {F0 : Nat} (hF : ∀ t, t < 4374 → mark F0 t = true → Cov C1 [t]) :
    ∀ n, RecOk (dfs1 LV F0 n) n
  | 0 => fun S g j e W acc _ _ _ _ _ _ _ h => absurd h (by simp [dfs1])
  | n + 1 => by
    intro S g j e W acc hS hn hj hWl hal hW hI h s hs
    rw [dfs1_succ, Bool.and_eq_true] at h
    have ih := dfs1_sound hLV hF n
    have st : ∀ (ph : Bool) (s a : Nat), s < 4374 → (Low S s ∧ (ph = true → Cov C1 [s])) → (a < 2 ^ (9 * 4374) ∧ Inv S a) → child LV (dfs1 LV F0 n) ph S g j e s a = true → Cov C1 (s :: S) :=
      fun ph s a _ h1 h2 h3 => child_sound hLV ih hS (by omega) h2.1 h2.2 h1.1 h1.2 h3
    have iv : ∀ s a, s < 4374 → (a < 2 ^ (9 * 4374) ∧ Inv S a) → Cov C1 (s :: S) → (Nat.xor a (bit s) < 2 ^ (9 * 4374) ∧ Inv S (Nat.xor a (bit s))) :=
      fun s a h1 h2 h3 => ⟨Nat.xor_lt_two_pow h2.1 (bit_lt h1), inv_step h2.2 h3⟩
    have hW0 : Nat.land W F0 < 2 ^ (9 * 4374) := Nat.lt_of_le_of_lt Nat.and_le_left hWl
    -- first the types that were already treated as first element, then the others
    have a1 : ∀ t, t < 4374 → mark (Nat.land W F0) t = true → Cov C1 (t :: S) := by
      refine loop_sound (R := fun s => Low S s ∧ (true = true → Cov C1 [s])) (Inv := fun a => a < 2 ^ (9 * 4374) ∧ Inv S a) (st true) iv 4375 (Nat.land W F0) acc hW0 (fun t ht h1 => ?_) ⟨hal, hI⟩ h.1
      rw [mk_land, Bool.and_eq_true] at h1
      exact ⟨((hW t ht).mp h1.1).2, fun _ => hF t ht h1.2⟩
    have hI1 : Inv S (Nat.xor acc (Nat.land W F0)) := by
      intro t ht h1
      rw [mk_xor] at h1
      cases c : mark acc t
      · exact hI t ht c
      · rw [c] at h1
        refine a1 t ht ?_
        cases c1 : mark (Nat.land W F0) t
        · rw [c1] at h1; exact absurd h1 (by decide)
        · rfl
    have a2 : ∀ t, t < 4374 → mark (Nat.xor W (Nat.land W F0)) t = true → Cov C1 (t :: S) := by
      refine loop_sound (R := fun s => Low S s ∧ (false = true → Cov C1 [s])) (Inv := fun a => a < 2 ^ (9 * 4374) ∧ Inv S a) (st false) iv 4375 (Nat.xor W (Nat.land W F0)) (Nat.xor acc (Nat.land W F0))
        (Nat.xor_lt_two_pow hWl hW0) (fun t ht h1 => ?_) ⟨Nat.xor_lt_two_pow hal hW0, hI1⟩ h.2
      rw [mk_xor, mk_land] at h1
      refine ⟨((hW t ht).mp ?_).2, fun h => absurd h (by decide)⟩
      cases c : mark W t
      · rw [c] at h1; simp at h1
      · rfl
    cases c : mark acc s
    · exact hI s hs.1 c
    · have c1 := (hW s hs.1).mpr ⟨c, hs⟩
      cases c2 : mark (Nat.land W F0) s
      · exact a2 s hs.1 (by rw [mk_xor, c1, c2]; rfl)
      · exact a1 s hs.1 c2

/-! ### One part of the first search -/
/-- `h0` is the result of the parts before `lo` -/
theorem part1_sound {LV : List (Nat × List Nat)} (hLV : ∀ P, P ∈ LV.map Prod.snd → Rng P → P.length ≤ 17 → en P = -1 → Good2 P) {r x lo hi : Nat} (hx : x < 4374)
    (hF : ∀ t, t < 4374 → mark (lower r) t = true → Cov C1 [t]) (h : part1 LV r x lo hi = true) (h0 : ∀ s, s < lo → Low [x] s → Cov C1 [s, x]) : ∀ s, s < hi → Low [x] s → Cov C1 [s, x] := by
  unfold part1 at h
  generalize lower r = F0 at h hF
  have hS : St [x] (row x) 1 2 := ⟨fun t ht => by rw [List.mem_singleton.mp ht]; exact hx, rfl, sum_one hx, by rw [en_single]; rfl⟩
  have hM : ∀ t, t < 4374 → (mark (big (row x) 0) t = false ↔ Low [x] t) := by
    intro t ht
    rw [hS.sum.big ht, hS.lo ht]
    by_cases c : 0 < cs [x] t
    · rw [decide_eq_true c]; constructor
      · intro h; exact absurd h (by decide)
      · intro h; omega
    · rw [decide_eq_false c]; constructor
      · intro _; omega
      · intro _; rfl
  have hMl : big (row x) 0 < 2 ^ (9 * 4374) := Nat.and_lt_two_pow _ HI_lt
  generalize big (row x) 0 = M at h hM hMl
  -- `x` and a type that was already treated as first element
  have first : ∀ t, Low [x] t → mark F0 t = true → Cov C1 [t, x] := by
    intro t ht h1
    refine Cov.perm C1.perm ((hF t ht.1 h1).step (s := x) ⟨hx, ?_⟩) (.swap _ _ _)
    rw [en_perm (.swap t x [])]; exact ht.2
  let acc : Nat := Nat.xor HI (Nat.land F0 (Nat.xor HI M))
  let W : Nat := Nat.xor acc M
  have hA : ∀ t, t < 4374 → mark acc t = !(mark F0 t && !mark M t) := by
    intro t ht
    show mark (Nat.xor HI (Nat.land F0 (Nat.xor HI M))) t = _
    rw [mk_xor, mk_land, mk_xor, mk_HI ht]
    cases mark F0 t <;> cases mark M t <;> rfl
  have hW : ∀ t, t < 4374 → mark W t = (!mark F0 t && !mark M t) := by
    intro t ht
    show mark (Nat.xor acc M) t = _
    rw [mk_xor, hA t ht]
    cases mark F0 t <;> cases mark M t <;> rfl
  have hAl : acc < 2 ^ (9 * 4374) := Nat.xor_lt_two_pow HI_lt (Nat.and_lt_two_pow _ (Nat.xor_lt_two_pow HI_lt hMl))
  have hWl : W < 2 ^ (9 * 4374) := Nat.xor_lt_two_pow hAl hMl
  have hB : ∀ n, below W n < 2 ^ (9 * 4374) := fun n => Nat.lt_of_le_of_lt Nat.and_le_left hWl
  have h : loop (fun s acc => child LV (dfs1 LV F0 11) false [x] (row x) 1 2 s acc) 4375 (Nat.xor (below W hi) (below W lo)) (Nat.xor acc (below W lo)) = true := h
  have hI : Inv [x] (Nat.xor acc (below W lo)) := by
    intro t ht h1
    rw [mk_xor, mk_below, hW t ht, hA t ht] at h1
    cases c1 : mark M t
    · have h2 := (hM t ht).mp c1
      cases c2 : mark F0 t
      · rw [c1, c2] at h1
        by_cases c3 : t < lo
        · exact h0 t c3 h2
        · rw [decide_eq_false c3] at h1; exact absurd h1 (by decide)
      · exact first t h2 c2
    · rw [c1] at h1; cases mark F0 t <;> simp_all
  have key := loop_sound (R := fun s => Low [x] s) (Q := fun s => Cov C1 [s, x]) (Inv := fun a => a < 2 ^ (9 * 4374) ∧ Inv [x] a)
    (fun s a hs h1 h2 h3 => child_sound hLV (dfs1_sound hLV hF 11) hS (by decide) h2.1 h2.2 h1 (fun h => absurd h (by decide)) h3)
    (fun s a hs h2 h3 => ⟨Nat.xor_lt_two_pow h2.1 (bit_lt hs), inv_step h2.2 h3⟩) 4375 (Nat.xor (below W hi) (below W lo)) (Nat.xor acc (below W lo)) (Nat.xor_lt_two_pow (hB hi) (hB lo))
    (fun t ht h1 => (hM t ht).mp (by
      rw [mk_xor, mk_below, mk_below, hW t ht] at h1
      cases c : mark M t
      · rfl
      · rw [c] at h1; simp at h1)) ⟨Nat.xor_lt_two_pow hAl (hB lo), hI⟩ h
  intro s hs h1
  by_cases c : s < lo
  · exact h0 s c h1
  · cases c2 : mark F0 s
    · refine key s h1.1 ?_
      rw [mk_xor, mk_below, mk_below, hW s h1.1, c2, (hM s h1.1).mpr h1, decide_eq_true hs, decide_eq_false c]; rfl
    · exact first s h1 c2
end BookCrossing.K6.Exact
