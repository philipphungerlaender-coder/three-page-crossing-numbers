import BookCrossing.K6.Exact.Sums
/-! The tests in the first search are correct. -/
namespace BookCrossing.K6.Exact
set_option exponentiation.threshold 40000
open BookCrossing
attribute [local irreducible] loop

theorem reach_sup {E : List Nat → Nat → Prop} {S T : List Nat} (h : Reach E S T) : ∃ L, T = L ++ S := by
  induction h with
  | refl S => exact ⟨[], rfl⟩
  | step _ _ ih => obtain ⟨L, h⟩ := ih; exact ⟨L ++ [_], by rw [h, List.append_assoc]; rfl⟩
/-- `S` has size `j`, energy `e - 1` and the sum of rows `g` -/
structure St (S : List Nat) (g j e : Nat) : Prop where
  rng : Rng S
  len : S.length = j
  sum : IsSum S g
  en : (e : Int) = Exact.en S + 1
theorem St.step {S : List Nat} {g j e s : Nat} (h : St S g j e) (hs : s < 4374) (hl : ∀ u, u < 4374 → cs (s :: S) u ≤ 255) (hj : j ≤ e + 1 + cs S s) :
    St (s :: S) (Nat.add g (row s)) (j + 1) (e + 1 + cs S s - j) where
  rng t ht := by
    rcases List.mem_cons.mp ht with e | e
    · rw [e]; exact hs
    · exact h.rng t e
  len := by rw [List.length_cons, h.len]
  sum := h.sum.cons hs hl
  en := by have h1 := en_cs s S; have h2 := h.en; have h3 := h.len; omega
theorem St.lo {S : List Nat} {g j e s : Nat} (h : St S g j e) (hs : s < 4374) : Low S s ↔ cs S s + e ≤ j + 1 := by
  have h1 := en_cs s S; have h2 := h.en; have h3 := h.len
  unfold Low; constructor
  · intro h4; omega
  · intro h4; exact ⟨hs, by omega⟩

/-! ### Adding the elements in another order -/
theorem rer_nil (n g k e : Nat) : rer (n + 1) g k e [] [] = true := rfl
theorem rer_nil' (n g k e t : Nat) (sk : List Nat) : rer (n + 1) g k e [] (t :: sk) = false := rfl
theorem rer_cons (n g k e r : Nat) (rs sk : List Nat) : rer (n + 1) g k e (r :: rs) sk =
    bif Nat.ble (e + 1 + dig g r) (k + 2) then Nat.ble k (e + 1 + dig g r) && rer n (Nat.add g (row r)) (k + 1) (e + 1 + dig g r - k) (sk ++ rs) [] else rer (n + 1) g k e rs (r :: sk) := by
  show force (Nat.add (Nat.succ e) (dig g r)) (fun x => bif Nat.ble x (Nat.add k 2) then an (Nat.ble k x) (rer n (Nat.add g (row r)) (Nat.succ k) (Nat.sub x k) (app sk rs) []) else rer (n + 1) g k e rs (r :: sk)) = _
  rw [force_eq, an_eq, app_eq]; rfl
theorem rer_sound {C : List Nat → Prop} (hC : ∀ {T T' : List Nat}, T.Perm T' → C T → C T') : ∀ (n : Nat) (rest sk S : List Nat) (g k e : Nat), St S g k e → Rng rest → Rng sk → S.length + rest.length + sk.length ≤ 17 →
    rer n g k e rest sk = true → Cov C S → Cov C (sk ++ rest ++ S)
  | 0, _, _, _, _, _, _, _, _, _, _, h, _ => absurd h (by intro h; exact absurd h (by simp [rer]))
  | n + 1, [], [], S, g, k, e, _, _, _, _, _, hc => hc
  | n + 1, [], t :: sk, S, g, k, e, _, _, _, _, h, _ => by rw [rer_nil'] at h; exact absurd h (by decide)
  | n + 1, r :: rs, sk, S, g, k, e, hS, hr, hk, hl, h, hc => by
    have h0 : r < 4374 := hr r (by simp)
    simp only [List.length_cons] at hl
    rw [rer_cons, hS.sum.dig h0] at h
    cases c : Nat.ble (e + 1 + cs S r) (k + 2)
    · rw [c, Bool.cond_false] at h
      have := rer_sound hC (n + 1) rs (r :: sk) S g k e hS hr.tail (fun t ht => by
        rcases List.mem_cons.mp ht with e | e
        · rw [e]; exact h0
        · exact hk t e) (by simp only [List.length_cons]; omega) h hc
      exact this.perm hC (List.perm_iff_count.mpr fun a => by simp only [List.count_append, List.count_cons]; omega)
    · rw [c, Bool.cond_true, Bool.and_eq_true] at h
      have h1 := ble_true c; have h2 := ble_true h.1
      have h3 : Low S r := (hS.lo h0).mpr (by omega)
      have h4 := hS.step h0 (fun u _ => small (by rw [List.length_cons]; omega) u) h2
      have := rer_sound hC n (sk ++ rs) [] (r :: S) _ _ _ h4 (fun t ht => by
        rcases List.mem_append.mp ht with e | e
        · exact hk t e
        · exact hr t (List.mem_cons_of_mem _ e)) (fun _ h => absurd h (by simp)) (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) h.2 (hc.step h3)
      exact this.perm hC (List.perm_iff_count.mpr fun a => by simp only [List.count_append, List.count_cons, List.count_nil]; omega)

/-! ### Good triples -/
theorem good_sound {a b s : Nat} (ha : a < 4374) (hb : b < 4374) (hs : s < 4374) (h : good a b s = true) : ∀ u, u < 4374 → 3 ≤ D a u + D b u + D s u := by
  intro u hu
  have h1 := beq_true h
  have h2 : Nat.add (two a b) (row s) = pk 4374 fun u => D a u + D b u + (255 - 2) + D s u := by
    unfold two
    rw [n_add, n_add, n_add, row_eq a ha, row_eq b hb, row_eq s hs, thr_eq, ← pk_add, ← pk_add, ← pk_add]
  have h3 := mk_land (Nat.add (two a b) (row s)) HI u
  rw [h1, mk_HI hu, Bool.and_true, h2] at h3
  unfold mark at h3
  rw [pk_mark (fun i _ => by have := D_le a i; have := D_le b i; have := D_le s i; omega) hu] at h3
  have := of_decide_eq_true h3.symm; omega
theorem zer_cons (s t : Nat) (S : List Nat) : zer s (t :: S) = bif Nat.beq (dig (row s) t) 0 then t :: zer s S else zer s S := rfl
theorem zer_spec {s : Nat} (hs : s < 4374) : ∀ {S : List Nat}, Rng S → (∃ Y, S.Perm (zer s S ++ Y)) ∧ ∀ t, t ∈ zer s S → D s t = 0
  | [], _ => ⟨⟨[], .refl _⟩, fun _ h => absurd h (by simp [zer])⟩
  | t :: S, h => by
    obtain ⟨⟨Y, h1⟩, h2⟩ := zer_spec hs h.tail
    have ht : t < 4374 := h t (by simp)
    rw [zer_cons, dig_row hs ht]
    cases c : Nat.beq (D s t) 0
    · exact ⟨⟨t :: Y, (h1.cons t).trans List.perm_middle.symm⟩, h2⟩
    · refine ⟨⟨Y, h1.cons t⟩, fun u hu => ?_⟩
      rcases List.mem_cons.mp hu with e | e
      · rw [e]; exact beq_true c
      · exact h2 u e
theorem oneGood_sound {s a : Nat} (ha : a < 4374) : ∀ {Z : List Nat}, Rng Z → oneGood s a Z = true → ∃ b Y, Z.Perm (b :: Y) ∧ D a b = 0 ∧ good a b s = true
  | [], _, h => absurd h (by simp [oneGood])
  | b :: Z, hr, h => by
    have h' : oo (an (Nat.beq (dig (row a) b) 0) (good a b s)) (oneGood s a Z) = true := h
    rw [oo_eq, an_eq, Bool.or_eq_true, Bool.and_eq_true, dig_row ha (hr b (by simp))] at h'
    rcases h' with ⟨h1, h2⟩ | h1
    · exact ⟨b, Z, .refl _, beq_true h1, h2⟩
    · obtain ⟨c, Y, h2, h3⟩ := oneGood_sound ha hr.tail h1
      exact ⟨c, b :: Y, (h2.cons b).trans (.swap _ _ _), h3⟩
theorem anyGood_sound {s : Nat} : ∀ {Z : List Nat}, Rng Z → anyGood s Z = true → ∃ a b Y, Z.Perm (a :: b :: Y) ∧ D a b = 0 ∧ good a b s = true
  | [], _, h => absurd h (by simp [anyGood])
  | a :: Z, hr, h => by
    have h' : oo (oneGood s a Z) (anyGood s Z) = true := h
    rw [oo_eq, Bool.or_eq_true] at h'
    rcases h' with h1 | h1
    · obtain ⟨b, Y, h2, h3⟩ := oneGood_sound (hr a (by simp)) hr.tail h1
      exact ⟨a, b, Y, h2.cons a, h3⟩
    · obtain ⟨b, c, Y, h2, h3⟩ := anyGood_sound hr.tail h1
      exact ⟨b, c, a :: Y, (h2.cons a).trans (List.perm_iff_count.mpr fun u => by simp only [List.count_cons]; omega), h3⟩
theorem hasGood_of {s : Nat} {S : List Nat} (hs : s < 4374) (hr : Rng S) (h : anyGood s (zer s S) = true) : HasGood (s :: S) := by
  obtain ⟨⟨Y, h1⟩, h2⟩ := zer_spec hs hr
  have hz : Rng (zer s S) := (hr.perm h1).left
  obtain ⟨a, b, Y', h3, h4, h5⟩ := anyGood_sound hz h
  have ha : a ∈ zer s S := h3.mem_iff.mpr (by simp)
  have hb : b ∈ zer s S := h3.mem_iff.mpr (by simp)
  refine ⟨a, b, s, Y' ++ Y, ?_, h4, by rw [D_symm]; exact h2 a ha, by rw [D_symm]; exact h2 b hb, good_sound (hz a ha) (hz b hb) hs h5⟩
  have h6 := (h1.trans (h3.append_right Y)).cons s
  exact h6.trans (List.perm_iff_count.mpr fun u => by simp only [List.count_append, List.count_cons]; omega)

/-! ### Subsets with negative energy -/
theorem pneg_of {S : List Nat} {t : Nat} (h : t ∈ S) (h1 : en S - 1 - dg S t ≤ -1) : PNeg S :=
  ⟨[t], S.erase t, List.perm_cons_erase h, by simp, by rw [en_erase h]; exact h1⟩
theorem PNeg.sup {S : List Nat} (L : List Nat) : PNeg S → PNeg (L ++ S)
  | ⟨R, U, h1, h2, h3⟩ => ⟨L ++ R, U, by rw [List.append_assoc]; exact h1.append_left L, by simp [h2], h3⟩
theorem anyDeg_sound {g b s d : Nat} : ∀ {S : List Nat}, Rng S → anyDeg g b s d S = true → ∃ t, t ∈ S ∧ b + D t t ≤ dig g t
  | [], _, h => absurd h (by simp [anyDeg])
  | t :: S, hr, h => by
    have ht : t < 4374 := hr t (by simp)
    have h' : oo (an (Nat.ble d (dig (row s) t)) (Nat.ble (Nat.add b (dig (row t) t)) (dig g t))) (anyDeg g b s d S) = true := h
    rw [oo_eq, an_eq, Bool.or_eq_true, Bool.and_eq_true, dig_row ht ht] at h'
    rcases h' with ⟨_, h1⟩ | h1
    · exact ⟨t, by simp, ble_true h1⟩
    · obtain ⟨u, h2, h3⟩ := anyDeg_sound hr.tail h1
      exact ⟨u, List.mem_cons_of_mem _ h2, h3⟩
theorem greS_cons (ih : Nat → Nat → Nat → List Nat → Bool) (g k e c t : Nat) (ts sk : List Nat) : greS ih g k e c (t :: ts) sk =
    bif Nat.beq (dig g t) (c + dig (row t) t) then Nat.ble (e + k) (c + 2) || ih (Nat.sub g (row t)) (k - 1) (e + k - (c + 2)) (sk ++ ts) else greS ih g k e c ts (t :: sk) := by
  show (bif _ then oo _ (force _ _) else _) = _
  rw [force_eq, oo_eq, app_eq]; rfl
theorem gre_sound : ∀ (n : Nat) (S : List Nat) (g k e : Nat), St S g k e → gre n g k e S = true → PNeg S
  | 0, _, _, _, _, _, h => absurd h (by simp [gre])
  | n + 1, S, g, k, e, hS, h => by
    have h' : force (mx g S) (fun c => greS (gre n) g k e c S []) = true := h
    rw [force_eq] at h'
    generalize mx g S = c at h'
    have key : ∀ (ts sk : List Nat), S.Perm (sk ++ ts) → greS (gre n) g k e c ts sk = true → PNeg S := by
      intro ts
      induction ts with
      | nil => intro sk _ h; exact absurd h (by simp [greS])
      | cons t ts jh =>
        intro sk p h
        have htS : t ∈ S := p.mem_iff.mpr (by simp)
        have ht : t < 4374 := hS.rng t htS
        rw [greS_cons, hS.sum.dig ht, dig_row ht ht] at h
        cases x : Nat.beq (cs S t) (c + D t t)
        · rw [x, Bool.cond_false] at h
          exact jh (t :: sk) (p.trans List.perm_middle) h
        · rw [x, Bool.cond_true, Bool.or_eq_true] at h
          have h1 := beq_true x
          have h2 := dg_cs S t; have h3 := hS.en; have h4 := hS.len
          have p' : S.Perm (t :: (sk ++ ts)) := p.trans List.perm_middle
          rcases h with h | h
          · have := ble_true h
            exact pneg_of htS (by omega)
          · by_cases x : e + k ≤ c + 2
            · exact pneg_of htS (by omega)
            · have h5 : Exact.en (sk ++ ts) = Exact.en S - 1 - dg S t := by
                have := en_dg t (sk ++ ts); rw [← en_perm p', ← dg_perm p'] at this; omega
              have h6 := p'.length_eq
              rw [List.length_cons] at h6
              have := gre_sound n (sk ++ ts) _ _ _ ⟨(hS.rng.perm p').tail, by omega, sum_drop ht (sum_perm p' hS.sum), by omega⟩ h
              obtain ⟨R, U, h7, h8, h9⟩ := this.sup [t]
              exact ⟨R, U, p'.trans h7, h8, h9⟩
    exact key S [] (.refl _) h'

/-! ### No triple with cost 3 for every element -/
theorem far_mk {c : Nat} (hc : c < 4374) : ∀ {S : List Nat}, Rng S → (∀ t, t ∈ S → D t c ≤ 3) → mark (far S) c = false
  | [], _, _ => mk_zero c
  | t :: S, hr, h => by
    show mark (Nat.lor (big (row t) 3) (far S)) c = false
    rw [mk_lor, far_mk hc hr.tail fun u hu => h u (List.mem_cons_of_mem _ hu), big_row (hr t (by simp)) hc, decide_eq_false (by have := h t (by simp); omega)]; rfl
theorem noTriple_sound {S : List Nat} {g j e : Nat} (hS : St S g j e) (hj : 1 ≤ j) (h : noTriple S g j = true) : NoTr S := by
  -- the three types ordered by their total costs
  have key : ∀ a, a < 4374 → ∀ b, b < 4374 → ∀ c, c < 4374 → D a b = 0 → D a c = 0 → D b c = 0 → (∀ t, t ∈ S → D a t + D b t + D c t = 3) → cs S a ≤ cs S b → cs S b ≤ cs S c → False := by
    intro a ha b hb c hc h1 h2 h3 h4 h5 h6
    have h7 : cs S a + cs S b + cs S c = 3 * j := by
      rw [← hS.len]
      have : ∀ T : List Nat, (∀ t, t ∈ T → D a t + D b t + D c t = 3) → cs T a + cs T b + cs T c = 3 * T.length := by
        intro T
        induction T with
        | nil => intro _; rfl
        | cons t T ih =>
          intro h
          have q1 := ih fun u hu => h u (List.mem_cons_of_mem _ hu)
          have q2 := h t (by simp)
          simp only [cs, List.length_cons]; rw [D_symm t a, D_symm t b, D_symm t c]; omega
      exact this S h4
    have f : ∀ x, x < 4374 → (∀ t, t ∈ S → D x t ≤ 3) → mark (far S) x = false := fun x hx q => far_mk hx hS.rng fun t ht => by rw [D_symm]; exact q t ht
    have fa := f a ha fun t ht => by have := h4 t ht; omega
    have fb := f b hb fun t ht => by have := h4 t ht; omega
    have fc := f c hc fun t ht => by have := h4 t ht; omega
    have lb : ∀ x y, big x y < 2 ^ (9 * 4374) := fun x y => Nat.and_lt_two_pow _ HI_lt
    have lf : ∀ T : List Nat, far T < 2 ^ (9 * 4374) := by
      intro T
      induction T with
      | nil => exact Nat.pow_pos (by decide)
      | cons t T ih => exact Nat.or_lt_two_pow (lb _ _) ih
    -- first loop
    have s1 : noTr1 g j (far S) a = true := by
      unfold noTriple at h
      refine loop_sound (R := fun _ => True) (Q := fun a => noTr1 g j (far S) a = true) (Inv := fun _ => True) (fun s acc _ _ _ h => h) (fun _ _ _ _ _ => trivial) 4375 (Nat.xor HI (Nat.lor (far S) (big g j))) 0
        (Nat.xor_lt_two_pow HI_lt (Nat.or_lt_two_pow (lf S) (lb _ _))) (fun _ _ _ => trivial) trivial h a ha ?_
      rw [mk_xor, mk_lor, mk_HI ha, fa, hS.sum.big ha, decide_eq_false (by omega)]; rfl
    have s1' : loop (fun b _ => noTr2 g (Nat.lor (far S) (big (row a) 0)) (3 * j - cs S a) b) 4375 (Nat.xor HI (Nat.lor (Nat.lor (far S) (big (row a) 0)) (big g ((3 * j - cs S a) / 2)))) 0 = true := by
      have : force (Nat.sub (Nat.mul 3 j) (dig g a)) (fun x => loop (fun b _ => noTr2 g (Nat.lor (far S) (big (row a) 0)) x b) 4375 (Nat.xor HI (Nat.lor (Nat.lor (far S) (big (row a) 0)) (big g (Nat.div x 2)))) 0) = true := s1
      rw [force_eq, hS.sum.dig ha] at this; exact this
    -- second loop
    have s2 : noTr2 g (Nat.lor (far S) (big (row a) 0)) (3 * j - cs S a) b = true := by
      refine loop_sound (R := fun _ => True) (Q := fun b => noTr2 g (Nat.lor (far S) (big (row a) 0)) (3 * j - cs S a) b = true) (Inv := fun _ => True) (fun s acc _ _ _ h => h) (fun _ _ _ _ _ => trivial) 4375
        (Nat.xor HI (Nat.lor (Nat.lor (far S) (big (row a) 0)) (big g ((3 * j - cs S a) / 2)))) 0 (Nat.xor_lt_two_pow HI_lt (Nat.or_lt_two_pow (Nat.or_lt_two_pow (lf S) (lb _ _)) (lb _ _))) (fun _ _ _ => trivial) trivial s1' b hb ?_
      rw [mk_xor, mk_lor, mk_lor, mk_HI hb, fb, big_row ha hb, hS.sum.big hb, decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
    have s2' : force (Nat.sub (3 * j - cs S a) (dig g b)) (fun y => Nat.beq (Nat.land (Nat.xor HI (Nat.lor (Nat.lor (far S) (big (row a) 0)) (Nat.lor (big (row b) 0) (big g y)))) (big g (Nat.sub y 1))) 0) = true := s2
    rw [force_eq, hS.sum.dig hb] at s2'
    have s3 := congrArg (fun x => mark x c) (beq_true s2')
    simp only [mk_land, mk_xor, mk_lor, mk_HI hc, fc, big_row ha hc, big_row hb hc, hS.sum.big hc, mk_zero, n_sub] at s3
    rw [decide_eq_false (by omega), decide_eq_false (by omega), decide_eq_false (by omega), decide_eq_true (by omega)] at s3
    exact absurd s3 (by decide)
  intro a ha b hb c hc h1 h2 h3
  apply Classical.byContradiction; intro hn
  have h4 : ∀ t, t ∈ S → D a t + D b t + D c t = 3 := fun t ht => Classical.byContradiction fun h => hn ⟨t, ht, h⟩
  have h1' := h1; have h2' := h2; have h3' := h3
  rw [D_symm] at h1' h2' h3'
  rcases Nat.le_total (cs S a) (cs S b) with x | x <;> rcases Nat.le_total (cs S b) (cs S c) with y | y <;> rcases Nat.le_total (cs S a) (cs S c) with z | z
  · exact key a ha b hb c hc h1 h2 h3 h4 x y
  · exact key a ha b hb c hc h1 h2 h3 h4 x y
  · exact key a ha c hc b hb h2 h1 h3' (fun t ht => by have := h4 t ht; omega) z y
  · exact key c hc a ha b hb h2' h3' h1 (fun t ht => by have := h4 t ht; omega) z x
  · exact key b hb a ha c hc h1' h3 h2 (fun t ht => by have := h4 t ht; omega) x z
  · exact key b hb c hc a ha h3 h1' h2' (fun t ht => by have := h4 t ht; omega) y z
  · exact key c hc b hb a ha h3' h2' h1' (fun t ht => by have := h4 t ht; omega) y x
  · exact key c hc b hb a ha h3' h2' h1' (fun t ht => by have := h4 t ht; omega) y x
end BookCrossing.K6.Exact
