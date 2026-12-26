import BookCrossing.K8.Facts
import BookCrossing.K8.Check_0_000
import BookCrossing.K8.Check_0_001
import BookCrossing.K8.Check_0_010
import BookCrossing.K8.Check_0_011
import BookCrossing.K8.Check_0_012
import BookCrossing.K8.Check_1_000
import BookCrossing.K8.Check_1_001
import BookCrossing.K8.Check_1_010
import BookCrossing.K8.Check_1_011
import BookCrossing.K8.Check_1_012
import BookCrossing.K8.Check_2_000
import BookCrossing.K8.Check_2_001
import BookCrossing.K8.Check_2_010
import BookCrossing.K8.Check_2_011
import BookCrossing.K8.Check_2_012
import BookCrossing.K8.Check_3_000
import BookCrossing.K8.Check_3_001
import BookCrossing.K8.Check_3_010
import BookCrossing.K8.Check_3_011
import BookCrossing.K8.Check_3_012
import BookCrossing.K8.Check_4_000
import BookCrossing.K8.Check_4_001
import BookCrossing.K8.Check_4_010
import BookCrossing.K8.Check_4_011
import BookCrossing.K8.Check_4_012
import BookCrossing.K8.Rows_0_0
import BookCrossing.K8.Rows_0_1
import BookCrossing.K8.Rows_1_0
import BookCrossing.K8.Rows_1_1
import BookCrossing.K8.Rows_2_0
import BookCrossing.K8.Rows_2_1
import BookCrossing.K8.Rows_3_0
import BookCrossing.K8.Rows_3_1
import BookCrossing.K8.Rows_4_0
import BookCrossing.K8.Rows_4_1
import BookCrossing.K8.Triples
import BookCrossing.K8.Exact
import BookCrossing.Cyclic.Cluster
/-!
# The lower bound for `K_{8,n}`

A list of `n` types either contains three types that belong to the three parts of a cluster, or it misses a part of every cluster.
In the second case the certificate gives `12 c ≥ 14 n² - 39 n - 600` (`no_triple`).
In the first case every other type has at least 7 crossings with these three types. If all types have exactly 7 (or are in the short list), the exact bound of `Exact.lean` holds, otherwise the three types can be removed (`step`).
-/
namespace BookCrossing.K8
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
open BookCrossing.Finite (B8)

theorem split_opt (p : Opt → Bool) (h0 : ((opt.drop 0).take 18).all p = true) (h1 : ((opt.drop 18).take 18).all p = true) (h2 : ((opt.drop 36).take 18).all p = true) (h3 : ((opt.drop 54).take 18).all p = true) :
    ∀ e, e ∈ opt → p e = true := by
  intro e he
  have h : opt = (opt.drop 0).take 18 ++ ((opt.drop 18).take 18 ++ ((opt.drop 36).take 18 ++ (opt.drop 54).take 18)) := rfl
  rw [h, List.mem_append, List.mem_append, List.mem_append] at he
  rcases he with h | h | h | h
  · exact List.all_eq_true.mp h0 e h
  · exact List.all_eq_true.mp h1 e h
  · exact List.all_eq_true.mp h2 e h
  · exact List.all_eq_true.mp h3 e h
theorem checks (d : Nat) (h : 2 * d ≤ 8) : C8.cap d = true ∧ C8.ChecksX (opt.map Opt.c) d ∧ ∀ e, e ∈ opt → C8.rowW mu opt d e.c = true := by
  refine ⟨cap d h, ?_, ?_⟩
  · rw [← optc_eq]
    match d, h with
    | 0, _ => exact ⟨k_0_000, k_0_001, k_0_010, k_0_011, k_0_012⟩
    | 1, _ => exact ⟨k_1_000, k_1_001, k_1_010, k_1_011, k_1_012⟩
    | 2, _ => exact ⟨k_2_000, k_2_001, k_2_010, k_2_011, k_2_012⟩
    | 3, _ => exact ⟨k_3_000, k_3_001, k_3_010, k_3_011, k_3_012⟩
    | 4, _ => exact ⟨k_4_000, k_4_001, k_4_010, k_4_011, k_4_012⟩
  · match d, h with
    | 0, _ => exact split_opt _ r_0_0 r_0_1 r_0_2 r_0_3
    | 1, _ => exact split_opt _ r_1_0 r_1_1 r_1_2 r_1_3
    | 2, _ => exact split_opt _ r_2_0 r_2_1 r_2_2 r_2_3
    | 3, _ => exact split_opt _ r_3_0 r_3_1 r_3_2 r_3_3
    | 4, _ => exact split_opt _ r_4_0 r_4_1 r_4_2 r_4_3
theorem opt_lt : ∀ e, e ∈ opt → e.g < 8 ∧ e.k < 6 := fun e he => by
  obtain ⟨h1, h2, h3, _⟩ := opt_base e he
  omega
/-- the certificate for all pairs of types -/
theorem ineq (x y : Ty 8) : (C8.lam : Int) + (C8.P x y + mu * wcl 48 (cno opt) (par opt) x y) ≤ C8.M * (Ty.co x y : Int) :=
  CC.all_pairsW ok geo mu opt closed opt_lt checks x y

/-! ### Lists that miss a part of every cluster -/
theorem dist_self {m : Nat} (x : Ty m) : dist x x = 0 := by unfold dist; rw [ite_eq_left (Nat.le_refl _)]; omega
theorem self_first (x : Ty 8) : C8.val v1 (rel x) = 2 * (Ty.co x x : Int) - 13 := by
  rw [val_first _ (rel_lt x), co_rel0 geo x x (dist_self x), Nat.min_self]

theorem no_triple (T : List (Ty 8)) (h : ∀ c, c < 48 → ∃ p, p < 3 ∧ ∀ x, x ∈ T → cno opt x = c → par opt x ≠ p) :
    14 * ((T.length : Int) * T.length) ≤ 12 * pairs (fun x y => (Ty.co x y : Int)) T + 39 * T.length + 600 := by
  have hW : 0 ≤ dsum (wcl 48 (cno opt) (par opt)) T := dsum_wcl _ _ T 48 fun c hc => by
    obtain ⟨p, hp, hq⟩ := h c hc
    refine ⟨p, hp, fun x hx e => ⟨hq x hx e, ?_⟩⟩
    cases h1 : get opt (code 8 (rel x)) with
    | none => rw [cno_none h1] at e; omega
    | some e' => rw [(cno_some h1).2]; exact (opt_base e' (get_some h1).1).2.2.1
  have h1 := CC.quad_W (C := C8) v1 kT rfl mu _ ineq T hW
  have e1 : ((C8.lam : Nat) : Int) = 187904819200 := rfl
  have e2 : ((v1.e : Nat) : Int) = 50331648 := rfl
  have e3 : ((C8.M : Nat) : Int) = 80530636800 := rfl
  have e4 : lsum (fun x : Ty 8 => C8.val v1 (rel x)) T = 2 * lsum (fun x : Ty 8 => (Ty.co x x : Int)) T - 13 * T.length := by
    rw [lsum_ext self_first, lsum_sub, lsum_smul, lsum_const]
  have h2 : (187904819200 : Int) * (T.length * T.length) + 50331648 * ((2 * lsum (fun x : Ty 8 => (Ty.co x x : Int)) T - 13 * T.length) * (2 * lsum (fun x : Ty 8 => (Ty.co x x : Int)) T - 13 * T.length))
      ≤ 80530636800 * (2 * pairs (fun x y : Ty 8 => (Ty.co x y : Int)) T + lsum (fun x : Ty 8 => (Ty.co x x : Int)) T) := by
    rw [← e1, ← e2, ← e3, ← e4]; exact h1
  generalize lsum (fun x : Ty 8 => (Ty.co x x : Int)) T = S at h2
  generalize pairs (fun x y : Ty 8 => (Ty.co x y : Int)) T = P at h2 ⊢
  generalize hs : 2 * S - 13 * (T.length : Int) = s at h2
  have h3 : (s - 400) * (s - 400) = s * s - 800 * s + 160000 := by grind
  have h4 := mul_self_nonneg (s - 400)
  rw [h3] at h4
  generalize s * s = r at h2 h4
  generalize (T.length : Int) * T.length = q at h2 ⊢
  omega

/-! ### Lists with a triple -/
/-- a type of a cluster: its gap and its page function after a permutation of the pages -/
theorem mem_cluster (x : Ty 8) {c p : Nat} (hc : c < 48) (h1 : cno opt x = c) (h2 : par opt x = p) :
    (x.g.val + 8 - 3 * p) % 8 = c / 6 ∧ code 8 (fun i => act (word (c % 6)) (rel x i)) ∈ base.getD p [] := by
  cases h3 : get opt (code 8 (rel x)) with
  | none => rw [cno_none h3] at h1; omega
  | some e =>
    obtain ⟨k1, k2⟩ := cno_some h3
    obtain ⟨m1, m2⟩ := get_some h3
    obtain ⟨g1, g2, g3, g4⟩ := opt_base e m1
    have hk : c % 6 = e.k := by omega
    have hp : e.p = p := by omega
    refine ⟨by omega, ?_⟩
    rw [hk, ← hp]
    have e1 : code 8 (fun i => act (word e.k) (rel x i)) = code 8 (fun i => act (word e.k) (uncode e.c i)) := code_congr fun i hi => by rw [m2, uncode_code (rel_lt x) i hi]
    rw [e1]; exact g4

/-- a type relative to the first type of the triple -/
def Rel (w : List Bool) (x y : Ty 8) : Prop := ∃ e, e ∈ F ∧ e.d = dist x y ∧ e.c = code 8 fun i => act w (rel y i)

theorem triple {c : Nat} (hc : c < 48) {x0 x1 x2 : Ty 8} (h0 : cno opt x0 = c ∧ par opt x0 = 0) (h1 : cno opt x1 = c ∧ par opt x1 = 1) (h2 : cno opt x2 = c ∧ par opt x2 = 2) :
    (∀ y : Ty 8, 8 ≤ Ty.co x0 y + (Ty.co x1 y + Ty.co x2 y) ∨ 7 ≤ Ty.co x0 y + (Ty.co x1 y + Ty.co x2 y) ∧ Rel (word (c % 6)) x0 y) ∧
      Rel (word (c % 6)) x0 x0 ∧ Rel (word (c % 6)) x0 x1 ∧ Rel (word (c % 6)) x0 x2 := by
  obtain ⟨a0, b0⟩ := mem_cluster x0 hc h0.1 h0.2
  obtain ⟨a1, b1⟩ := mem_cluster x1 hc h1.1 h1.2
  obtain ⟨a2, b2⟩ := mem_cluster x2 hc h2.1 h2.2
  have g0 := x0.g.isLt; have g1 := x1.g.isLt; have g2 := x2.g.isLt
  generalize word (c % 6) = w at *
  have own : ∀ (x : Ty 8) (p : Nat), p < 3 → dist x0 x = 3 * p → code 8 (fun i => act w (rel x i)) ∈ base.getD p [] → Rel w x0 x := by
    intro x p hp hd hb
    obtain ⟨e, e1, e2, e3⟩ := base_F p hp _ hb
    exact ⟨e, e1, by rw [e2, hd], e3⟩
  refine ⟨fun y => ?_, own x0 0 (by decide) (by rw [dist_self]) b0, own x1 1 (by decide) (by unfold dist; split <;> omega) b1, own x2 2 (by decide) (by unfold dist; split <;> omega) b2⟩
  have gy := y.g.isLt
  obtain ⟨d0, l0, m0, c0⟩ := co_crel geo x0 y
  obtain ⟨d1, l1, m1, c1⟩ := co_crel geo x1 y
  obtain ⟨d2, l2, m2, c2⟩ := co_crel geo x2 y
  have ht := tri_all (dist x0 y) (dist_lt x0 y) d0 l0 d1 l1 d2 l2 m0 (by rw [m1]; unfold dist; (repeat' split) <;> omega) (by rw [m2]; unfold dist; (repeat' split) <;> omega)
  have hv : ∀ i, i < 8 → act w (rel y i) < 3 := fun i hi => act_lt w (rel_lt y i hi)
  have h := tri3_sound (by decide) (by decide) ht b0 b1 b2 (fun i => act w (rel y i)) hv
  have key : ∀ (x : Ty 8) (d : Nat), crel 8 d (uncode (code 8 fun i => act w (rel x i))) (fun i => act w (rel y i)) = crel 8 d (rel x) (rel y) := fun x d => by
    rw [crel_congr d (uncode_code fun i hi => act_lt w (rel_lt x i hi)) fun _ _ => rfl]
    exact crel_act w d (rel_lt x) (rel_lt y)
  rw [key, key, key, ← c0, ← c1, ← c2] at h
  exact h

/-- the bound for a list of types: the exact value or a bound that is larger for `n ≥ 202` -/
def Good (T : List (Ty 8)) : Prop :=
  (∃ c : Nat, (c : Int) ≤ pairs (fun x y => (Ty.co x y : Int)) T ∧ B8 T.length c) ∨ 14 * ((T.length : Int) * T.length) ≤ 12 * pairs (fun x y => (Ty.co x y : Int)) T + 39 * T.length + 600

theorem pairs_nonneg {ι : Type} {G : ι → ι → Int} (h : ∀ x y, 0 ≤ G x y) : ∀ T : List ι, 0 ≤ pairs G T
  | [] => Int.le_refl _
  | a :: T => Int.add_nonneg (lsum_nonneg fun b _ => h a b) (pairs_nonneg h T)
theorem good_small (T : List (Ty 8)) (h : T.length ≤ 8) : Good T := by
  right
  have h1 := pairs_nonneg (G := fun x y : Ty 8 => (Ty.co x y : Int)) (fun _ _ => Int.natCast_nonneg _) T
  have h2 : ((T.length : Int) * T.length) ≤ 8 * T.length := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  omega

theorem good_all : ∀ (n : Nat) (T : List (Ty 8)), T.length = n → Good T := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro T hn
    by_cases hs : T.length ≤ 8
    · exact good_small T hs
    by_cases ht : ∀ c, c < 48 → ∃ p, p < 3 ∧ ∀ x, x ∈ T → cno opt x = c → par opt x ≠ p
    · exact .inr (no_triple T ht)
    -- a triple
    obtain ⟨c, hc, hp⟩ : ∃ c, c < 48 ∧ ∀ p, p < 3 → ∃ x, x ∈ T ∧ cno opt x = c ∧ par opt x = p := by
      apply Classical.byContradiction
      intro h1
      apply ht
      intro c hc
      apply Classical.byContradiction
      intro h2
      apply h1
      refine ⟨c, hc, fun p hp => ?_⟩
      apply Classical.byContradiction
      intro h3
      exact h2 ⟨p, hp, fun x hx e e' => h3 ⟨x, hx, e, e'⟩⟩
    obtain ⟨x0, t0, u0⟩ := hp 0 (by decide)
    obtain ⟨x1, t1, u1⟩ := hp 1 (by decide)
    obtain ⟨x2, t2, u2⟩ := hp 2 (by decide)
    obtain ⟨hy, r0, r1, r2⟩ := triple hc u0 u1 u2
    generalize word (c % 6) = w at hy r0 r1 r2
    by_cases hF : ∀ y, y ∈ T → Rel w x0 y
    · -- all types are in the short list
      left
      have ex : ∀ y : Ty 8, ∃ e : Ent, y ∈ T → e ∈ F ∧ e.d = dist x0 y ∧ e.c = code 8 fun i => act w (rel y i) := fun y => by
        by_cases h : y ∈ T
        · obtain ⟨e, he⟩ := hF y h; exact ⟨e, fun _ => he⟩
        · exact ⟨⟨0, 0, []⟩, fun h' => absurd h' h⟩
      let e : Ty 8 → Ent := fun y => Classical.choose (ex y)
      have he : ∀ y, y ∈ T → e y ∈ F ∧ (e y).d = dist x0 y ∧ (e y).c = code 8 fun i => act w (rel y i) := fun y => Classical.choose_spec (ex y)
      exact Exact.bound T _ e (fun y hy => (he y hy).1) (fun y hy z hz => congrArg Nat.cast (co_ent geo w x0 y z (e y) (e z) (he y hy).2.1 (he y hy).2.2 (he z hz).2.1 (he z hz).2.2)) (by omega)
    · -- one type has 8 crossings with the triple
      obtain ⟨y0, s0, s1⟩ : ∃ y0, y0 ∈ T ∧ ¬ Rel w x0 y0 := by
        apply Classical.byContradiction
        intro h; apply hF; intro y hy
        apply Classical.byContradiction
        intro h'; exact h ⟨y, hy, h'⟩
      have n01 : x1 ≠ x0 := fun e => by have a := u0.2; have b := u1.2; rw [e] at b; omega
      have n02 : x2 ≠ x0 := fun e => by have a := u0.2; have b := u2.2; rw [e] at b; omega
      have n12 : x2 ≠ x1 := fun e => by have a := u1.2; have b := u2.2; rw [e] at b; omega
      obtain ⟨T3, p⟩ := perm_three t0 t1 t2 n01 n02 n12
      have s2 : y0 ∈ T3 := by
        have h := p.mem_iff.mp s0
        simp only [List.mem_cons] at h
        rcases h with h | h | h | h
        · exact absurd (h ▸ r0) s1
        · exact absurd (h ▸ r1) s1
        · exact absurd (h ▸ r2) s1
        · exact h
      have len : T.length = T3.length + 3 := by have := p.length_eq; simpa using this
      have e1 : pairs (fun x y : Ty 8 => (Ty.co x y : Int)) T = pairs (fun x y : Ty 8 => (Ty.co x y : Int)) (x0 :: x1 :: x2 :: T3) := pairs_perm _ (fun x y => by rw [Ty.co_symm]) p
      have e2 : lsum (fun y => (Ty.co x0 y : Int) + ((Ty.co x1 y : Int) + (Ty.co x2 y : Int))) T3 = lsum (fun y => (Ty.co x0 y : Int)) T3 + (lsum (fun y => (Ty.co x1 y : Int)) T3 + lsum (fun y => (Ty.co x2 y : Int)) T3) := by rw [lsum_add, lsum_add]
      have h1 : 1 ≤ lsum (fun y => (Ty.co x0 y : Int) + ((Ty.co x1 y : Int) + (Ty.co x2 y : Int)) - 7) T3 := by
        refine Int.le_trans ?_ (le_lsum (fun y _ => ?_) s2)
        · have := (hy y0).resolve_right fun h => s1 h.2
          show (1 : Int) ≤ (Ty.co x0 y0 : Int) + ((Ty.co x1 y0 : Int) + (Ty.co x2 y0 : Int)) - 7
          omega
        · have : 7 ≤ Ty.co x0 y + (Ty.co x1 y + Ty.co x2 y) := by rcases hy y with h | h <;> omega
          show (0 : Int) ≤ (Ty.co x0 y : Int) + ((Ty.co x1 y : Int) + (Ty.co x2 y : Int)) - 7
          omega
      rw [lsum_sub, lsum_const, e2] at h1
      have h2 : pairs (fun x y : Ty 8 => (Ty.co x y : Int)) T3 + 7 * T3.length + 1 ≤ pairs (fun x y : Ty 8 => (Ty.co x y : Int)) T := by
        rw [e1]
        simp only [pairs, lsum]
        omega
      rcases ih T3.length (by omega) T3 rfl with ⟨c', h3, h4⟩ | h3
      · left
        refine ⟨c' + 7 * T3.length + 1, by simp only [Int.natCast_add, Int.natCast_mul]; omega, ?_⟩
        rw [len]
        exact h4.step (by omega)
      · right
        rw [len]
        have e3 : ((T3.length + 3 : Nat) : Int) * ((T3.length + 3 : Nat) : Int) = (T3.length : Int) * T3.length + 6 * T3.length + 9 := by simp only [Int.natCast_add]; grind
        rw [e3]
        simp only [Int.natCast_add]
        generalize (T3.length : Int) * T3.length = q at h3 ⊢
        omega

/-- Every 3-page drawing of `K_{8,n}` has at least as many crossings as the drawings of `Better.lean`, or at least `(14 n² - 39 n - 600) / 12`. -/
theorem lower_two (n : Nat) (D : BookDrawing 8 n 3) : B8 n (crossings D) ∨ 14 * (n * n) ≤ 12 * crossings D + 39 * n + 600 := by
  obtain ⟨T, h1, h2⟩ := exists_types_pairs (by decide) n D
  rcases good_all n T h1 with ⟨c, h3, h4⟩ | h3
  · left
    rw [h1] at h4
    have h5 : c ≤ crossings D := by omega
    unfold B8 at h4 ⊢; omega
  · right
    rw [h1] at h3
    have h5 : 14 * ((n : Int) * n) ≤ 12 * (crossings D : Int) + 39 * n + 600 := by omega
    have h6 : ((14 * (n * n) : Nat) : Int) ≤ ((12 * crossings D + 39 * n + 600 : Nat) : Int) := by simp only [Int.natCast_mul, Int.natCast_add]; exact h5
    exact Int.ofNat_le.mp h6

/-- Every 3-page drawing of `K_{8,n}` has at least `(7 n² - 21 n - 300) / 6` crossings. -/
theorem lower_bound (n : Nat) (D : BookDrawing 8 n 3) : 7 * (n * n) ≤ 6 * crossings D + 21 * n + 300 := by
  rcases lower_two n D with h | h
  · unfold B8 at h; omega
  · omega

/-- For `n ≥ 198` every 3-page drawing of `K_{8,n}` has at least `(7 n² - 21 n - 6 + r) / 6` crossings with `r = 0`, `2`, `8` for `n ≡ 0`, `1`, `2` modulo 3. -/
theorem lower_bound_large (n : Nat) (hn : 198 ≤ n) (D : BookDrawing 8 n 3) : B8 n (crossings D) := by
  rcases lower_two n D with h | h
  · exact h
  · unfold B8 Finite.r8
    by_cases h200 : n = 200
    · subst h200; show 7 * (200 * 200) + 8 ≤ _; omega
    · have h1 : n * n % 3 = (n % 3) * (n % 3) % 3 := Nat.mul_mod n n 3
      have h7 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
      generalize n * n = q at *
      rcases h7 with h7 | h7 | h7 <;> rw [h7] at h1 ⊢ <;> simp at h1 ⊢ <;> omega
end BookCrossing.K8
