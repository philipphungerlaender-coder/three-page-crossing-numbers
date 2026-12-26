import BookCrossing.K6.Exact.Dfs2
import BookCrossing.K6.Exact.LV
/-! Symmetries: it suffices to treat one first element for every orbit. -/
namespace BookCrossing.K6.Exact
set_option exponentiation.threshold 40000
open BookCrossing

theorem pairs_mem {F G : Nat → Nat → Int} : ∀ {L : List Nat}, (∀ a, a ∈ L → ∀ b, b ∈ L → F a b = G a b) → pairs F L = pairs G L
  | [], _ => rfl
  | a :: L, h => by
    simp only [pairs]
    rw [lsum_congr fun b hb => h a (by simp) b (List.mem_cons_of_mem _ hb), pairs_mem fun x hx y hy => h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)]

variable {φ ψ : Nat → Nat}
theorem map_rng (h : Aut φ ψ) {T : List Nat} (hT : Rng T) : Rng (T.map φ) := by
  intro t ht
  obtain ⟨u, h1, h2⟩ := List.mem_map.mp ht
  rw [← h2]; exact h.l.lt u (hT u h1)
theorem map_back (h : Aut φ ψ) {T : List Nat} (hT : Rng T) : (T.map φ).map ψ = T := by
  rw [List.map_map]
  conv => rhs; rw [← List.map_id T]
  exact List.map_congr_left fun t ht => h.inv t (hT t ht)
theorem en_map (h : Aut φ ψ) {T : List Nat} (hT : Rng T) : en (T.map φ) = en T := by
  unfold en
  rw [pairs_map, List.length_map, pairs_mem fun a ha b hb => by show Fd (φ a) (φ b) = Fd a b; unfold Fd; rw [h.l.cost a (hT a ha) b (hT b hb)]]

theorem C2.map (h : Aut φ ψ) {T : List Nat} (hT : Rng T) (h1 : C2 T) : C2 (T.map φ) := by
  refine ⟨by rw [List.length_map, en_map h hT]; exact h1.1, fun h2 h3 => ?_⟩
  rw [List.length_map] at h2
  rw [en_map h hT] at h3
  obtain ⟨a, b, c, ha, hb, hc, x, y, z⟩ := h1.2 h2 h3
  have m : ∀ t, t ∈ T → φ t ∈ T.map φ := fun t ht => List.mem_map_of_mem ht
  rcases h.l.bef with q | q
  · exact ⟨φ a, φ b, φ c, m a ha, m b hb, m c hc, q a (hT a ha) b (hT b hb) x, q b (hT b hb) c (hT c hc) y, q c (hT c hc) a (hT a ha) z⟩
  · exact ⟨φ c, φ b, φ a, m c hc, m b hb, m a ha, q b (hT b hb) c (hT c hc) y, q a (hT a ha) b (hT b hb) x, q c (hT c hc) a (hT a ha) z⟩
theorem Good2.map (h : Aut φ ψ) {P : List Nat} (hP : Rng P) (h1 : Good2 P) : Good2 (P.map φ) := by
  intro R hR h2 h3
  have hR' := map_rng h.symm hR
  have e : (R.map ψ ++ P).map φ = R ++ P.map φ := by rw [List.map_append, map_back h.symm hR]
  have hr : Rng (R.map ψ ++ P) := fun t ht => by
    rcases List.mem_append.mp ht with x | x
    · exact hR' t x
    · exact hP t x
  rw [← e]
  refine (h1 (R.map ψ) hR' (fun R' h4 h5 => h2 R' h4 (by rw [List.length_map] at h5; exact h5)) ?_).map h hr
  rw [← en_map h hr, e]; exact h3
theorem C1.map (h : Aut φ ψ) {T : List Nat} (hT : Rng T) (h1 : C1 T) : C1 (T.map φ) := by
  have surj : ∀ u, u < 4374 → ∃ v, v < 4374 ∧ φ v = u := fun u hu => ⟨ψ u, h.r.lt u hu, h.inv' u hu⟩
  rcases h1 with ⟨a, b, c, R, h2, h3, h4, h5, h6⟩ | ⟨R, U, h2, h3, h4⟩ | ⟨R, P, h2, h3, h4⟩ | h1
  · have hr := hT.perm h2
    have ha := hr a (by simp); have hb := hr b (by simp); have hc := hr c (by simp)
    refine .inl ⟨φ a, φ b, φ c, R.map φ, h2.map φ, by rw [h.l.cost a ha b hb]; exact h3, by rw [h.l.cost a ha c hc]; exact h4, by rw [h.l.cost b hb c hc]; exact h5, fun u hu => ?_⟩
    obtain ⟨v, hv, rfl⟩ := surj u hu
    rw [h.l.cost a ha v hv, h.l.cost b hb v hv, h.l.cost c hc v hv]; exact h6 v hv
  · have hr := hT.perm h2
    refine .inr (.inl ⟨R.map φ, U.map φ, by rw [← List.map_append]; exact h2.map φ, fun x => h3 (List.map_eq_nil_iff.mp x), by rw [en_map h hr.right]; exact h4⟩)
  · have hr := hT.perm h2
    exact .inr (.inr (.inl ⟨R.map φ, P.map φ, by rw [← List.map_append]; exact h2.map φ, by rw [en_map h hr.right]; exact h3, h4.map h hr.right⟩))
  · refine .inr (.inr (.inr ?_))
    unfold Fin0 at *
    rw [en_map h hT, List.length_map]
    rcases h1 with h1 | ⟨h1, h2 | ⟨h2, h3, h4⟩⟩
    · exact .inl h1
    · exact .inr ⟨h1, .inl h2⟩
    · refine .inr ⟨h1, .inr ⟨h2, h3, fun a ha b hb c hc x y z => ?_⟩⟩
      obtain ⟨a', ha', rfl⟩ := surj a ha
      obtain ⟨b', hb', rfl⟩ := surj b hb
      obtain ⟨c', hc', rfl⟩ := surj c hc
      rw [h.l.cost _ ha' _ hb'] at x; rw [h.l.cost _ ha' _ hc'] at y; rw [h.l.cost _ hb' _ hc'] at z
      obtain ⟨t, ht, h5⟩ := h4 a' ha' b' hb' c' hc' x y z
      refine ⟨φ t, List.mem_map_of_mem ht, ?_⟩
      rw [h.l.cost _ ha' t (hT t ht), h.l.cost _ hb' t (hT t ht), h.l.cost _ hc' t (hT t ht)]; exact h5

theorem reach_map (h : Aut φ ψ) {S T : List Nat} (h1 : Reach Low S T) : Rng S → Rng T ∧ Reach Low (S.map φ) (T.map φ) := by
  induction h1 with
  | refl S => intro hS; exact ⟨hS, .refl _⟩
  | step h2 _ ih =>
    intro hS
    have hS' : Rng _ := fun t ht => (List.mem_cons.mp ht).elim (fun e => by rw [e]; exact h2.1) (hS t)
    obtain ⟨h3, h4⟩ := ih hS'
    exact ⟨h3, .step ⟨h.l.lt _ h2.1, by have := h2.2; rw [← en_map h hS'] at this; exact this⟩ h4⟩
/-- transport of the result of the first search -/
theorem Cov.map (h : Aut φ ψ) {x : Nat} (hx : x < 4374) (h1 : Cov C1 [x]) : Cov C1 [φ x] := by
  intro T hT
  have hr : Rng [φ x] := fun t ht => by rw [List.mem_singleton.mp ht]; exact h.l.lt x hx
  obtain ⟨h2, h3⟩ := reach_map h.symm hT hr
  have e : [φ x].map ψ = [x] := by show [ψ (φ x)] = [x]; rw [h.inv x hx]
  rw [e] at h3
  have h4 := (h1 _ h3).map h (map_rng h.symm h2)
  rw [map_back h.symm h2] at h4; exact h4

/-! ### Ranks of the orbits -/
/-- the rank of the orbit of `t` -/
def rk (t : Nat) : Nat := dig RK t
/-- the first element that is treated for the rank `r` -/
def root (r : Nat) : Nat := roots.getD r 0
/-- the permutations of the pages as words in two transpositions, see `act` -/
def words : List (List Bool) := [[], [true], [false], [true, false], [false, true], [true, false, true]]
/-- `p` holds for all numbers less than `n` -/
noncomputable def allB (p : Nat → Bool) (n : Nat) : Bool := Nat.rec (motive := fun _ => Bool) true (fun i ih => an (p i) ih) n
theorem allB_sound {p : Nat → Bool} : ∀ {n : Nat}, allB p n = true → ∀ i, i < n → p i = true
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, h, i, hi => by
    have h : an (p n) (allB p n) = true := h
    rw [an_eq, Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with c | c
    · exact allB_sound h.2 i c
    · rw [c]; exact h.1
theorem rk_lt : ∀ t, t < 4374 → Nat.blt (dig RK t) 70 = true := allB_sound (by decide +kernel)
theorem rk_cd : ∀ t, t < 4374 → Nat.beq (dig RK t) (dig RK (Nat.mod t 729)) = true := allB_sound (by decide +kernel)
theorem RK_lt : Nat.blt RK (Nat.pow 2 39366) = true := by decide +kernel
theorem root_lt : ∀ r, r < 70 → root r < 729 := by decide +kernel
/-- every page function arises from the first element of its rank by a permutation of the pages and possibly a reflection -/
theorem orbit : ∀ c, c < 729 → (words.any fun w => Nat.beq (pagA w (root (rk c))) c || Nat.beq (pagA w (refA (root (rk c)))) c) = true := by decide +kernel

/-- every type arises from the first element of its rank by a symmetry -/
theorem exists_aut (t : Nat) (ht : t < 4374) : rk t < 70 ∧ ∃ φ ψ, Aut φ ψ ∧ φ (root (rk t)) = t := by
  have h1 : rk t < 70 := by have := rk_lt t ht; rw [Check.blt_eq] at this; exact of_decide_eq_true this
  refine ⟨h1, ?_⟩
  have h2 : rk t = rk (cd t) := beq_true (rk_cd t ht)
  have h3 := orbit (cd t) (cd_lt t)
  rw [← h2, List.any_eq_true] at h3
  obtain ⟨w, _, h3⟩ := h3
  have hg := gap_lt t
  have rot : ∀ u, u = cd t → rotA (gap t) u = t := by
    intro u hu
    unfold rotA
    rw [hu, show gap (cd t) = 0 by unfold gap cd; omega, show cd (cd t) = cd t by unfold cd; omega, Nat.zero_add, Nat.mod_eq_of_lt hg, mk_gap_cd ht]
  rw [Bool.or_eq_true] at h3
  rcases h3 with h3 | h3
  · exact ⟨_, _, (aut_rot (gap t) (by omega)).comp (aut_pag w), rot _ (beq_true h3)⟩
  · exact ⟨_, _, (aut_rot (gap t) (by omega)).comp ((aut_pag w).comp aut_ref), rot _ (beq_true h3)⟩

theorem pk_digits (x : Nat) : ∀ n, x < 2 ^ (9 * n) → x = pk n fun i => x / 2 ^ (9 * i) % 512
  | 0, h => by rw [pk_nil]; exact Nat.lt_one_iff.mp h
  | n + 1, h => by
    have key : ∀ m, x % 2 ^ (9 * m) = pk m fun i => x / 2 ^ (9 * i) % 512 := by
      intro m
      induction m with
      | zero => rw [pk_nil]; exact Nat.mod_one x
      | succ m ih =>
        rw [pk_succ, ← ih, Nat.mul_add 9, Nat.pow_add, Nat.mod_mul]
    rw [← key (n + 1), Nat.mod_eq_of_lt h]
theorem mk_lower {r t : Nat} (hr : r < 70) (ht : t < 4374) (h : mark (lower r) t = true) : rk t < r := by
  have h1 : RK < 2 ^ (9 * 4374) := by have := RK_lt; rw [Check.blt_eq, n_pow, lit1] at this; exact of_decide_eq_true this
  have h2 : RK = pk 4374 rk := (pk_digits RK 4374 h1).trans (pk_congr fun i _ => (dig_def RK i).symm)
  have h3 : ∀ i, i < 4374 → rk i ≤ 255 + r := fun i hi => by have := (exists_aut i hi).1; omega
  unfold lower at h
  rw [mk_land, mk_HI ht, Bool.and_true, n_sub, n_mul, n_add, ONES_eq, ← pk_smul, h2, pk_sub fun i hi => by have := h3 i hi; omega] at h
  unfold mark at h
  rw [pk_mark (fun i _ => by omega) ht] at h
  have := of_decide_eq_true h; omega

/-! ### All first elements -/
/-- the parts of the first search for the rank `r`, starting with the second element `lo` -/
def Parts (r : Nat) : Nat → List Nat → Prop
  | lo, [] => lo = 4374
  | lo, hi :: L => part1 LV r (root r) lo hi = true ∧ Parts r hi L
theorem parts_sound (hLV : ∀ P, P ∈ LV.map Prod.snd → Rng P → P.length ≤ 17 → en P = -1 → Good2 P) {r : Nat} (hr : r < 70) (hF : ∀ t, t < 4374 → mark (lower r) t = true → Cov C1 [t]) :
    ∀ (L : List Nat) (lo : Nat), Parts r lo L → (∀ s, s < lo → Low [root r] s → Cov C1 [s, root r]) → ∀ s, Low [root r] s → Cov C1 [s, root r]
  | [], lo, h, h0, s, hs => h0 s (by have h : lo = 4374 := h; rw [h]; exact hs.1) hs
  | hi :: L, lo, h, h0, s, hs =>
    parts_sound hLV hr hF L hi h.2 (part1_sound hLV (Nat.lt_trans (root_lt r hr) (by decide)) hF h.1 h0) s hs
/-- If all parts of the first search are successful, `C1` holds for all sets that arise from a single element. -/
theorem all_cov (hLV : ∀ P, P ∈ LV.map Prod.snd → Rng P → P.length ≤ 17 → en P = -1 → Good2 P) (H : ∀ r, r < 70 → ∃ L, Parts r 0 L) : ∀ x, x < 4374 → Cov C1 [x] := by
  have key : ∀ r, ∀ t, t < 4374 → rk t < r → Cov C1 [t] := by
    intro r
    induction r with
    | zero => intro t _ h; exact absurd h (Nat.not_lt_zero _)
    | succ r ih =>
      intro t ht h
      by_cases c : rk t < r
      · exact ih t ht c
      · obtain ⟨h1, φ, ψ, h2, h3⟩ := exists_aut t ht
        have e : rk t = r := by omega
        rw [e] at h1 h3
        obtain ⟨L, hL⟩ := H r h1
        have hx : root r < 4374 := Nat.lt_trans (root_lt r h1) (by decide)
        have h4 : Cov C1 [root r] := .intro (.inr (.inr (.inr (.inl (by rw [en_single]; exact Int.le_refl _)))))
          (parts_sound hLV h1 (fun t ht h5 => ih t ht (mk_lower h1 ht h5)) L 0 hL fun s h => absurd h (Nat.not_lt_zero _))
        rw [← h3]; exact h4.map h2 hx
  intro x hx
  exact key 70 x hx (exists_aut x hx).1
end BookCrossing.K6.Exact
