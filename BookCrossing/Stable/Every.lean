import BookCrossing.Stable.Invariant
/-!
# Every drawing of `K_{3,4}` has one of finitely many patterns
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

theorem Good.re {C : Cf} (h : Good C) (s t : Nat → Nat) : Good (C.re s t) := ⟨fun _ _ => h.1 _ _, fun _ _ => h.2 _ _⟩
theorem pk12_lt (g : Nat → Nat) (h : ∀ e, g e < 3) : pk12 g < 531441 := by
  have k : ∀ a b N : Nat, a < 3 → b < N → Nat.add a (Nat.mul 3 b) < 3 * N := fun a b N ha hb => by
    show a + 3 * b < 3 * N
    omega
  exact k _ _ 177147 (h 0) (k _ _ 59049 (h 1) (k _ _ 19683 (h 2) (k _ _ 6561 (h 3) (k _ _ 2187 (h 4) (k _ _ 729 (h 5) (k _ _ 243 (h 6) (k _ _ 81 (h 7) (k _ _ 27 (h 8) (k _ _ 9 (h 9) (k _ _ 3 (h 10) (h 11)))))))))))

/-- after a change of the names, the vertices lie in one of the five cyclic orders -/
theorem exists_order {C : Cf} (hg : Good C) (hd : Dist C) : ∃ s0 s1 s2 t0 t1 t2 t3 k : Nat, P3 s0 s1 s2 ∧ P4 t0 t1 t2 t3 ∧ k < 5 ∧
    Same (zz (C.re (e3 s0 s1 s2) (e4 t0 t1 t2 t3)).x (C.re (e3 s0 s1 s2) (e4 t0 t1 t2 t3)).y) (can k) := by
  let P : List Nat := [C.x 0, C.x 1, C.x 2, C.y 0, C.y 1, C.y 2, C.y 3]
  have m0 : C.x 0 ∈ P := by simp [P]
  have m1 : C.x 1 ∈ P := by simp [P]
  have m2 : C.x 2 ∈ P := by simp [P]
  have n0 : C.y 0 ∈ P := by simp [P]
  have n1 : C.y 1 ∈ P := by simp [P]
  have n2 : C.y 2 ∈ P := by simp [P]
  have n3 : C.y 3 ∈ P := by simp [P]
  have h1 : C.x 1 ≠ C.x 0 := fun e => hd.1.1 e.symm
  have h2 : C.x 2 ≠ C.x 0 ∧ C.x 2 ≠ C.x 1 := ⟨fun e => hd.1.2.1 e.symm, fun e => hd.1.2.2 e.symm⟩
  have h3 : C.y 1 ≠ C.y 0 := fun e => hd.2.1.1 e.symm
  have h4 : C.y 2 ≠ C.y 0 ∧ C.y 2 ≠ C.y 1 := ⟨fun e => hd.2.1.2.1 e.symm, fun e => hd.2.1.2.2 e.symm⟩
  have h5 : C.y 3 ≠ C.y 0 ∧ C.y 3 ≠ C.y 1 ∧ C.y 3 ≠ C.y 2 := ⟨fun e => hd.2.2.1 e.symm, fun e => hd.2.2.2.1 e.symm, fun e => hd.2.2.2.2 e.symm⟩
  have lt : ∀ z, z ∈ P → rk P z < 7 := fun z hz => rk_lt_length z P hz
  have g := allGood3_true
  unfold allGood3 at g
  have g0 := List.all_eq_true.1 g _ (mem_seven (lt _ m0))
  have g1 := List.all_eq_true.1 g0 _ (mem_seven (lt _ m1))
  rw [ne1_of (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro v rfl; exact rk_ne m1 m0 h1), Bool.not_true, Bool.false_or] at g1
  have g2 := List.all_eq_true.1 g1 _ (mem_seven (lt _ m2))
  rw [ne1_of (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro v (rfl | rfl) <;> first | exact rk_ne m2 m0 h2.1 | exact rk_ne m2 m1 h2.2), Bool.not_true, Bool.false_or] at g2
  obtain ⟨r, hr, g⟩ := List.any_eq_true.1 g2
  obtain ⟨w, hw, g⟩ := List.any_eq_true.1 g
  have hr7 : r < 7 := by
    simp only [seven, List.mem_cons, List.not_mem_nil, or_false] at hr; omega
  have hw5 : w < 5 := by
    simp only [five, List.mem_cons, List.not_mem_nil, or_false] at hw; omega
  let φ : Nat → Nat := fun z => rot r (rk P z)
  have hφ : ∀ u v w, u ∈ P → v ∈ P → w ∈ P → cyc (φ u) (φ v) (φ w) = cyc u v w := by
    intro u v w hu hv hw
    show cyc (rot r (rk P u)) (rot r (rk P v)) (rot r (rk P w)) = _
    rw [rot_cyc r _ _ _ hr7 (lt u hu) (lt v hv) (lt w hw), rk_cyc hu hv hw]
  have hinj : ∀ u v, u ∈ P → v ∈ P → u ≠ v → φ u ≠ φ v := by
    intro u v hu hv huv
    have k := rk_ne hu hv huv
    have l1 := lt u hu
    have l2 := lt v hv
    show (rk P u + r) % 7 ≠ (rk P v + r) % 7
    omega
  have hlt : ∀ u, φ u < 7 := fun u => Nat.mod_lt _ (by decide)
  obtain ⟨k, -, km, k0, k1, k2⟩ := mt_spec (wa w) (fun i => φ (C.x i)) 0 1 2 g
  have kP : ∀ a, C.x (k a) ∈ P := by
    intro a
    rcases km a with e | e | e <;> rw [e] <;> assumption
  have hwa : ∀ v, v ∈ wa w → ∃ a, v = φ (C.x (k a)) := by
    intro v hv
    have hl : wa w = [ent (wa w) 0, ent (wa w) 1, ent (wa w) 2] := by
      simp only [five, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [hl, k0, k1, k2] at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  have hna : ∀ j, C.y j ∈ P → ∀ v, v ∈ wa w → φ (C.y j) ≠ v := by
    intro j hj v hv
    obtain ⟨a, rfl⟩ := hwa v hv
    exact hinj _ _ hj (kP a) (hg.2 _ _).symm
  have g4 := allGood4_true
  unfold allGood4 at g4
  have f0 := List.all_eq_true.1 g4 w hw
  have f1 := List.all_eq_true.1 f0 (φ (C.y 0)) (mem_seven (hlt _))
  rw [ne1_of (hna 0 n0), Bool.not_true, Bool.false_or] at f1
  have f2 := List.all_eq_true.1 f1 (φ (C.y 1)) (mem_seven (hlt _))
  rw [ne1_of (by
    intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · exact hinj _ _ n1 n0 h3
    · exact hna 1 n1 v hv), Bool.not_true, Bool.false_or] at f2
  have f3 := List.all_eq_true.1 f2 (φ (C.y 2)) (mem_seven (hlt _))
  rw [ne1_of (by
    intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · exact hinj _ _ n2 n1 h4.2
    · rcases List.mem_cons.1 hv with rfl | hv
      · exact hinj _ _ n2 n0 h4.1
      · exact hna 2 n2 v hv), Bool.not_true, Bool.false_or] at f3
  have f4 := List.all_eq_true.1 f3 (φ (C.y 3)) (mem_seven (hlt _))
  rw [ne1_of (by
    intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · exact hinj _ _ n3 n2 h5.2.2
    · rcases List.mem_cons.1 hv with rfl | hv
      · exact hinj _ _ n3 n1 h5.2.1
      · rcases List.mem_cons.1 hv with rfl | hv
        · exact hinj _ _ n3 n0 h5.1
        · exact hna 3 n3 v hv), Bool.not_true, Bool.false_or] at f4
  obtain ⟨l, -, lm, l0, l1, l2, l3⟩ := mt4_spec (wb w) (fun j => φ (C.y j)) 0 1 2 3 f4
  have lP : ∀ a, C.y (l a) ∈ P := by
    intro a
    rcases lm a with e | e | e | e <;> rw [e] <;> assumption
  have ci := can_inj hw5
  have c0 : can w 0 = φ (C.x (k 0)) := k0
  have c1 : can w 1 = φ (C.x (k 1)) := k1
  have c2 : can w 2 = φ (C.x (k 2)) := k2
  have d0 : can w 3 = φ (C.y (l 0)) := l0
  have d1 : can w 4 = φ (C.y (l 1)) := l1
  have d2 : can w 5 = φ (C.y (l 2)) := l2
  have d3 : can w 6 = φ (C.y (l 3)) := l3
  have kn : ∀ a b, a < 7 → b < 7 → a ≠ b → can w a = φ (C.x (k a)) → can w b = φ (C.x (k b)) → k a ≠ k b := fun a b ha hb hab ea eb e => ci a b ha hb hab (by rw [ea, eb, e])
  have ln : ∀ a b, a < 4 → b < 4 → a ≠ b → can w (a + 3) = φ (C.y (l a)) → can w (b + 3) = φ (C.y (l b)) → l a ≠ l b := fun a b ha hb hab ea eb e => ci (a + 3) (b + 3) (by omega) (by omega) (by omega) (by rw [ea, eb, e])
  have hs : P3 (k 0) (k 1) (k 2) := by
    refine ⟨three_cases (km 0), three_cases (km 1), three_cases (km 2), kn 0 1 (by decide) (by decide) (by decide) c0 c1, kn 0 2 (by decide) (by decide) (by decide) c0 c2, kn 1 2 (by decide) (by decide) (by decide) c1 c2⟩
  have ht : P4 (l 0) (l 1) (l 2) (l 3) := by
    refine ⟨four_cases (lm 0), four_cases (lm 1), four_cases (lm 2), four_cases (lm 3), ln 0 1 (by decide) (by decide) (by decide) d0 d1, ln 0 2 (by decide) (by decide) (by decide) d0 d2, ln 0 3 (by decide) (by decide) (by decide) d0 d3,
      ln 1 2 (by decide) (by decide) (by decide) d1 d2, ln 1 3 (by decide) (by decide) (by decide) d1 d3, ln 2 3 (by decide) (by decide) (by decide) d2 d3⟩
  refine ⟨k 0, k 1, k 2, l 0, l 1, l 2, l 3, w, hs, ht, hw5, ?_⟩
  have key : ∀ u, u < 7 → zz (C.re (e3 (k 0) (k 1) (k 2)) (e4 (l 0) (l 1) (l 2) (l 3))).x (C.re (e3 (k 0) (k 1) (k 2)) (e4 (l 0) (l 1) (l 2) (l 3))).y u ∈ P ∧
      can w u = φ (zz (C.re (e3 (k 0) (k 1) (k 2)) (e4 (l 0) (l 1) (l 2) (l 3))).x (C.re (e3 (k 0) (k 1) (k 2)) (e4 (l 0) (l 1) (l 2) (l 3))).y u) := by
    intro u hu
    rcases lt7 hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨kP 0, c0⟩
    · exact ⟨kP 1, c1⟩
    · exact ⟨kP 2, c2⟩
    · exact ⟨lP 0, d0⟩
    · exact ⟨lP 1, d1⟩
    · exact ⟨lP 2, d2⟩
    · exact ⟨lP 3, d3⟩
  intro u v x hu hv hx
  rw [(key u hu).2, (key v hv).2, (key x hx).2, hφ _ _ _ (key u hu).1 (key v hv).1 (key x hx).1]

theorem mem_perms3 {a b c : Nat} (h : P3 a b c) : [a, b, c] ∈ perms3 := by
  rcases P3_cases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
theorem perms3_ok : ∀ L, L ∈ perms3 → P3 (ent L 0) (ent L 1) (ent L 2) := by decide +kernel
theorem perms4_ok : ∀ L, L ∈ perms4 → P4 (ent L 0) (ent L 1) (ent L 2) (ent L 3) := by decide +kernel

/-- A property that does not depend on the names of the vertices is rare if all patterns with this property are rare. -/
theorem rare_all {Z : Cf → Prop} (hZ : ∀ C s0 s1 s2 t0 t1 t2 t3, P3 s0 s1 s2 → P4 t0 t1 t2 t3 → Good C → Dist C → Z C → Z (C.re (e3 s0 s1 s2) (e4 t0 t1 t2 t3)))
    (h : ∀ k I, k < 5 → I < 531441 → (∃ C, Good C ∧ cpat k I C ∧ Z C) → Rare (cpat k I)) : Rare fun C => Dist C ∧ Z C := by
  have h1 : Rare fun C => ∃ L, L ∈ perms3 ∧ ∃ M, M ∈ perms4 ∧ ∃ k, k ∈ five ∧ ∃ I, I ∈ List.range 531441 ∧ (Good C ∧ cpat k I (C.re (pl3 L) (pl4 M)) ∧ Z (C.re (pl3 L) (pl4 M))) := by
    refine Rare.list _ _ fun L hL => Rare.list _ _ fun M hM => Rare.list _ _ fun k hk => Rare.list _ _ fun I hI => ?_
    have hk5 : k < 5 := by
      simp only [five, List.mem_cons, List.not_mem_nil, or_false] at hk; omega
    by_cases e : ∃ C, Good C ∧ cpat k I C ∧ Z C
    · exact ((h k I hk5 (List.mem_range.1 hI) e).re (perms3_ok L hL) (perms4_ok M hM)).mono fun C _ hC => hC.2.1
    · exact Rare.false.mono fun C hg hC => e ⟨_, hC.1.re _ _, hC.2⟩
  refine h1.mono fun C hg hC => ?_
  obtain ⟨s0, s1, s2, t0, t1, t2, t3, k, hs, ht, hk, ho⟩ := exists_order hg hC.1
  let g : Nat → Nat := fun e => (C.re (e3 s0 s1 s2) (e4 t0 t1 t2 t3)).c (ent eaL e) (ent ebL e)
  have hg3 : ∀ e, g e < 3 := fun e => hg.1 _ _
  refine ⟨[s0, s1, s2], mem_perms3 hs, [t0, t1, t2, t3], P4_mem ht, k, mem_five hk, pk12 g, List.mem_range.2 (pk12_lt g hg3), hg, ⟨ho, fun a b ha hb => ?_⟩, hZ C _ _ _ _ _ _ _ hs ht hg hC.1 hC.2⟩
  obtain ⟨e1, e2, e3'⟩ := ed_spec ha hb
  show _ = up (pk12 g) (ed a b)
  rw [up_pk12 g hg3 e1]
  show (C.re (e3 s0 s1 s2) (e4 t0 t1 t2 t3)).c a b = (C.re (e3 s0 s1 s2) (e4 t0 t1 t2 t3)).c (ent eaL (ed a b)) (ent ebL (ed a b))
  rw [e2, e3']

/-! ## Names of the pages in the order of their first occurrence -/
/-- the pages `I` with other names -/
def rpg (p q I : Nat) : Nat := pk12 fun e => rn p q (up I e)
theorem cpat_pg {k I : Nat} {C : Cf} (h : cpat k I C) (p q : Nat) : cpat k (rpg p q I) (C.pg (rn p q)) := by
  refine ⟨h.1, fun a b ha hb => ?_⟩
  obtain ⟨e1, -, -⟩ := ed_spec ha hb
  show rn p q (C.c a b) = up (pk12 fun e => rn p q (up I e)) (ed a b)
  rw [up_pk12 (fun e => rn p q (up I e)) (fun e => rn_lt _ _ _) e1, h.2 a b ha hb]
theorem exists_names (I : Nat) : ∃ p q, p < 3 ∧ q < 3 ∧ p ≠ q ∧ nrmI (rpg p q I) = true := by
  have h1 := allL_spec 4 firstOk first [up I 8, up I 9, up I 10, up I 11] rfl (by simp [up_lt])
  have h2 : ((Nat.blt (sd 1 (up I 8) [up I 9, up I 10, up I 11]) 3 && !(Nat.beq (up I 8) (sd 1 (up I 8) [up I 9, up I 10, up I 11]))) &&
      (Nat.beq (ren 1 (up I 8) [up I 9, up I 10, up I 11] (up I 8)) 0 && nrm ([up I 9, up I 10, up I 11].map (ren 1 (up I 8) [up I 9, up I 10, up I 11])))) = true := h1
  simp only [Bool.and_eq_true] at h2
  obtain ⟨⟨h3, h4⟩, h5, h6⟩ := h2
  have hq : sd 1 (up I 8) [up I 9, up I 10, up I 11] < 3 := Nat.le_of_ble_eq_true h3
  have hne : up I 8 ≠ sd 1 (up I 8) [up I 9, up I 10, up I 11] := by
    intro e
    rw [← e, Nat.beq_refl] at h4
    exact Bool.noConfusion h4
  refine ⟨up I 8, sd 1 (up I 8) [up I 9, up I 10, up I 11], up_lt I 8, hq, hne, ?_⟩
  have u : ∀ e, e < 12 → up (rpg (up I 8) (sd 1 (up I 8) [up I 9, up I 10, up I 11]) I) e = rn (up I 8) (sd 1 (up I 8) [up I 9, up I 10, up I 11]) (up I e) := fun e he =>
    up_pk12 (fun e => rn (up I 8) (sd 1 (up I 8) [up I 9, up I 10, up I 11]) (up I e)) (fun e => rn_lt _ _ _) he
  unfold nrmI
  rw [u 8 (by decide), u 9 (by decide), u 10 (by decide), u 11 (by decide), Bool.and_eq_true, Bool.and_eq_true]
  exact ⟨Nat.ble_eq_true_of_le (pk12_lt _ fun e => rn_lt _ _ _), h5, h6⟩
/-- it is enough to know that the pattern with other names of the pages is rare -/
theorem rare_names {k I p q : Nat} (hp : p < 3) (hq : q < 3) (hpq : p ≠ q) (h : Rare (cpat k (rpg p q I))) : Rare (cpat k I) :=
  (h.pg hp hq hpq).mono fun _ _ hC => cpat_pg hC p q

/-! ## The second certificate is rarely different from 0 -/
theorem known_cases {k I : Nat} (h : nrmI I = true) : known2 k I = true ∨ hit (row D3 k (Nat.div I 6561)) (Nat.mod I 6561) = true ∨ hit (row D4 k (Nat.div I 6561)) (Nat.mod I 6561) = true := by
  unfold known2
  rw [h]
  cases hit (row D3 k (Nat.div I 6561)) (Nat.mod I 6561) <;> cases hit (row D4 k (Nat.div I 6561)) (Nat.mod I 6561) <;> simp
theorem rare_negative : Rare fun C => Dist C ∧ Hv C < 0 := by
  refine rare_all (fun C s0 s1 s2 t0 t1 t2 t3 hs ht _ _ h => by rw [Hv_re C hs ht]; exact h) ?_
  rintro k I hk - ⟨C, hg, hC, hv⟩
  obtain ⟨p, q, hp, hq, hpq, hn⟩ := exists_names I
  refine rare_names hp hq hpq ?_
  have hv' : Hv C = val k (rpg p q I) := by rw [← Hv_pg hg hp hq hpq]; exact Hv_pat hk (cpat_pg hC p q)
  rcases known_cases (k := k) hn with h | h | h
  · exact rare2 hk h
  · have := val_D3 hk (nrmI_lt hn) h; omega
  · have := val_D4 hk (nrmI_lt hn) h; omega
theorem rare_pos : Rare fun C => Dist C ∧ 1 ≤ Hv C := rare_positive rare_negative
end BookCrossing.Stable
