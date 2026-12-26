import BookCrossing.K6.Exact.Dfs1
/-! The second search is correct: if it is successful for `P`, every set that contains `P` and has energy at most 1 has the property `C2`. -/
namespace BookCrossing.K6.Exact
set_option exponentiation.threshold 40000
open BookCrossing
attribute [local irreducible] loop

/-- the energy is not too small -/
def Lower (T : List Nat) : Prop := (lo T.length : Int) ≤ en T + 1
/-- what the recursive call has to give -/
def Rec2Ok (P : List Nat) (ih : Rec2) : Prop := ∀ (R : List Nat) (g j e W : Nat), St (R ++ P) g j e → W < 2 ^ (9 * 4374) → (∀ t, Canon P R t → mark W t = true) → ih R g j e W = true →
  ∀ T, Reach (Canon P) R T → Lower (T ++ P)

theorem top_complete {g s d : Nat} (hs : s < 4374) : ∀ {R : List Nat}, Rng R → (∀ t, t ∈ R → dig g t + D s t ≤ D t t + (if t ≤ s then d else d - 1)) → top g s d R = true
  | [], _, _ => rfl
  | t :: R, hr, h => by
    have ht : t < 4374 := hr t (by simp)
    show an (Nat.ble (Nat.add (dig g t) (dig (row s) t)) (Nat.add (dig (row t) t) (bif Nat.ble t s then d else Nat.sub d 1))) (top g s d R) = true
    rw [an_eq, top_complete hs hr.tail fun u hu => h u (List.mem_cons_of_mem _ hu), dig_row hs ht, dig_row ht ht, Bool.and_true]
    apply Nat.ble_eq_true_of_le
    have h1 := h t (by simp)
    rw [Check.ble_eq]
    by_cases c : t ≤ s
    · rw [ite_eq_left c] at h1; rw [decide_eq_true c]; exact h1
    · rw [ite_eq_right c] at h1; rw [decide_eq_false c]; exact h1

theorem child2_sound {P : List Nat} {ih : Rec2} (hi : Rec2Ok P ih) {R : List Nat} {g j e s : Nat} (hS : St (R ++ P) g j e) (hs : Canon P R s) (h : child2 ih R g j e s = true) :
    ∀ T, Reach (Canon P) (s :: R) T → Lower (T ++ P) := by
  obtain ⟨h0, h1, h2⟩ := hs
  have hlen := hS.len
  have hl' : (s :: (R ++ P)).length = j + 1 := by rw [List.length_cons, hlen]
  -- costs in the larger set
  have hd : ∀ t, dg (s :: (R ++ P)) t = cs (R ++ P) t + D s t - j - D t t := by
    intro t; rw [dg_cs, hl']; simp only [cs]; omega
  unfold child2 at h
  rw [force_eq, oo_eq, force_eq, an_eq, an_eq, force_eq, hS.sum.dig h0] at h
  have ht : top g s (cs (R ++ P) s) R = true := by
    apply top_complete h0 hS.rng.left
    intro t ht
    have h3 := h2 t ht
    rw [hd, hd] at h3
    rw [hS.sum.dig (hS.rng.left t ht)]
    have h4 := D_symm s t
    split
    · omega
    · omega
  rw [ht, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨h3, h4, h5⟩ := h
  have h3 : j ≤ e + 1 + cs (R ++ P) s := ble_true h3
  have h4 := ble_true h4
  unfold new2 at h5
  rw [an_eq, Bool.and_eq_true] at h5
  obtain ⟨h5, h6⟩ := h5
  have hb : ∀ u, u < 4374 → cs (s :: (R ++ P)) u ≤ 255 := by
    intro u hu
    have h7 := mk_land (Nat.add g (row s)) HI u
    rw [beq_true h5, mk_zero, mk_HI hu, Bool.and_true, sum_row hS.sum.eq h0] at h7
    unfold mark at h7
    rw [pk_mark (fun i hi => by have := hS.sum.le i hi; have := D_le s i; simp only [cs]; omega) hu] at h7
    have := of_decide_eq_false h7.symm; omega
  have hS' : St (s :: R ++ P) (Nat.add g (row s)) (j + 1) (e + 1 + cs (R ++ P) s - j) := hS.step h0 hb h3
  generalize hW : Nat.land (big (Nat.add g (row s)) (Nat.sub (cs (R ++ P) s) 1)) (Nat.xor HI (big (Nat.add g (row s)) (Nat.sub (Nat.add j 2) (Nat.sub (Nat.add (Nat.succ e) (cs (R ++ P) s)) j)))) = W at h6
  have hWl : W < 2 ^ (9 * 4374) := by rw [← hW]; exact Nat.and_lt_two_pow _ (Nat.xor_lt_two_pow HI_lt (Nat.and_lt_two_pow _ HI_lt))
  refine hi (s :: R) (Nat.add g (row s)) (j + 1) (e + 1 + cs (R ++ P) s - j) W hS' hWl (fun t ht => ?_) h6
  obtain ⟨h7, h8, h9⟩ := ht
  have h10 := (hS'.lo h7).mp ⟨h7, h8⟩
  have h11 := h9 s (by simp)
  have h12 : ∀ u, dg (t :: (s :: R ++ P)) u = cs (s :: R ++ P) u + D t u - (j + 1) - D u u := by
    intro u; rw [dg_cs, List.length_cons, hS'.len]; simp only [cs]; omega
  rw [h12, h12] at h11
  have h13 : cs (s :: R ++ P) s = cs (R ++ P) s + D s s := rfl
  rw [← hW, mk_land, mk_xor, mk_HI h7, hS'.sum.big h7, hS'.sum.big h7]
  have e1 : Nat.sub (cs (R ++ P) s) 1 = cs (R ++ P) s - 1 := rfl
  have e2 : Nat.sub (Nat.add j 2) (Nat.sub (Nat.add (Nat.succ e) (cs (R ++ P) s)) j) = j + 2 - (e + 1 + cs (R ++ P) s - j) := rfl
  rw [e1, e2, decide_eq_true (by omega), decide_eq_false (by omega)]; rfl

theorem dfs2_succ (n : Nat) (R : List Nat) (g j e W : Nat) : dfs2 (n + 1) R g j e W = (Nat.ble (lo j) e && loop (fun s _ => child2 (dfs2 n) R g j e s) 4375 W 0) := by
  show an _ _ = _
  rw [an_eq]; rfl
theorem dfs2_sound (P : List Nat) : ∀ n, Rec2Ok P (dfs2 n)
  | 0 => fun R g j e W _ _ _ h => absurd h (by simp [dfs2])
  | n + 1 => by
    intro R g j e W hS hWl hW h T hT
    rw [dfs2_succ, Bool.and_eq_true] at h
    cases hT with
    | refl =>
      have := ble_true h.1
      have := hS.en; have := hS.len
      unfold Lower; rw [hS.len]; omega
    | step h1 h2 =>
      refine child2_sound (dfs2_sound P n) hS h1 ?_ T h2
      exact loop_sound (R := fun _ => True) (Q := fun s => child2 (dfs2 n) R g j e s = true) (Inv := fun _ => True) (fun s acc _ _ _ h => h) (fun _ _ _ _ _ => trivial) 4375 W 0 hWl (fun _ _ _ => trivial) trivial h.2 _ h1.1 (hW _ h1)

theorem rows_sum : ∀ {S : List Nat}, Rng S → rows S = pk 4374 (cs S)
  | [], _ => (pk_zero _).symm
  | t :: S, h => by
    show Nat.add (rows S) (row t) = _
    rw [rows_sum h.tail]; exact sum_row rfl (h t (by simp))
theorem len_eq : ∀ S : List Nat, len S = S.length
  | [] => rfl
  | _ :: S => by show len S + 1 = _; rw [len_eq S, List.length_cons]
/-- Sets with energy -1 and at most 5 elements contain three vertices that cannot be ordered. -/
theorem start2_sound {P : List Nat} (h : start2 P = true) (hP : Rng P) (he : en P = -1) (hc : P.length ≤ 5 → Cyc P) : Good2 P := by
  apply good2_of (by omega)
  unfold start2 at h
  rw [force_eq, an_eq, Bool.and_eq_true, len_eq] at h
  have h1 := ble_true h.1
  have hS : St ([] ++ P) (rows P) P.length 0 := ⟨hP, rfl, ⟨rows_sum hP, fun u _ => small (S := P) (by omega) u⟩, by rw [List.nil_append, he]; rfl⟩
  intro R hR
  refine ⟨dfs2_sound P 20 [] (rows P) P.length 0 (Nat.xor HI (big (rows P) (Nat.succ P.length))) hS (Nat.xor_lt_two_pow HI_lt (Nat.and_lt_two_pow _ HI_lt)) (fun t ht => ?_) h.2 R hR, fun h2 _ => ?_⟩
  · have := (hS.lo ht.1).mp ⟨ht.1, ht.2.1⟩
    rw [mk_xor, mk_HI ht.1, hS.sum.big ht.1, decide_eq_false (by show ¬ P.length + 1 < _; omega)]; rfl
  · rw [List.length_append] at h2
    obtain ⟨a, b, c, h3, h4, h5, h6⟩ := hc (by omega)
    exact ⟨a, b, c, List.mem_append_right _ h3, List.mem_append_right _ h4, List.mem_append_right _ h5, h6⟩
end BookCrossing.K6.Exact
