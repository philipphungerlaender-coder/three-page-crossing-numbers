import BookCrossing.Cyclic.FullAll
import BookCrossing.Cyclic.Local
/-! The tests for blocks of 9 rows, the inequality for all pairs of types, and the bounds for lists of types without a good triple. -/
namespace BookCrossing.Cyclic
open BookCrossing BookCrossing.Check

theorem code_split (n : Nat) (f : Nat → Nat) : code (n + 2) f = 9 * code n (fun i => f (i + 2)) + code 2 f := by
  induction n with
  | zero => simp [code]
  | succ n ih =>
    show code (n + 2) f + f (n + 2) * 3 ^ (n + 2) = 9 * (code n (fun i => f (i + 2)) + f (n + 2) * 3 ^ n) + code 2 f
    rw [ih, Nat.pow_add]; grind

/-! ### Sums over unordered pairs -/
theorem pairs_add {ι : Type} (F G : ι → ι → Int) : ∀ L : List ι, pairs (fun a b => F a b + G a b) L = pairs F L + pairs G L
  | [] => rfl
  | a :: L => by simp only [pairs]; rw [lsum_add (F a), pairs_add F G L]; omega
theorem pairs_const {ι : Type} (c : Int) : ∀ L : List ι, 2 * pairs (fun _ _ => c) L = c * ((L.length : Int) * L.length - L.length)
  | [] => by simp [pairs]
  | a :: L => by
    have ih := pairs_const c L
    simp only [pairs, List.length_cons, Int.natCast_add, Int.natCast_one]
    rw [lsum_const, Int.mul_add, ih]; grind
theorem pairs_two {ι : Type} (q : ι → Int) : ∀ L : List ι, pairs (fun a b => q a + q b) L = ((L.length : Int) - 1) * lsum q L
  | [] => by simp [pairs, lsum]
  | a :: L => by
    have ih := pairs_two q L
    simp only [pairs, lsum, List.length_cons, Int.natCast_add, Int.natCast_one]
    rw [lsum_add (fun _ => q a) q, lsum_const, ih]; grind

namespace FC
variable (C : FC)
/-- test for 9 rows -/
noncomputable def blkT (d a : Nat) : Bool := allI (fun c => or (C.opt.any fun j => Nat.beq j.c c) (C.rowT d c)) 2 (Nat.mul 9 a)
/-- all tests for the distance `d` -/
structure Tests (d : Nat) : Prop where
  blocks : ∀ p, p ∈ [0, 1, 3, 4, 5] → ∀ a, a < 3 ^ (C.k - 2) → C.blkT d (p * 3 ^ (C.k - 2) + a) = true
  rows : ∀ e, e ∈ C.opt → C.rowO d e.c = true
/-- small facts about the data -/
structure Facts : Prop where
  k2 : 2 ≤ C.k
  cap : C.Cap
  geo : Geo C.m
  q1 : Nat.beq (swp C.b C.m 1 C.qp) C.qp = true
  q2 : Nat.beq (swp C.b C.m 2 C.qp) C.qp = true
  closed : closedO C = true
  opt : ∀ e, e ∈ C.opt → e.g < C.m ∧ e.k < 6
  mask : C.moT = true
variable {C}

theorem all_rows (h : C.Facts) {d : Nat} (ht : C.Tests d) : ∀ f : Nat → Nat, (∀ i, i < C.k + 3 → f i < 3) → code C.m f ∈ C.opt.map Opt.c ∨ Row C d f := by
  refine five_patterns C.k (fun f => code C.m f ∈ C.opt.map Opt.c ∨ Row C d f) (fun f hf hr => ?_) (fun f hf hr => ?_) (fun x y z hm f hf hx hy hz => ?_)
  · rcases hr with hr | hr
    · exact .inl ((closedO_sound h.closed hf).1 hr)
    · exact .inr (row_swA h.cap h.q1 hf hr)
  · rcases hr with hr | hr
    · exact .inl ((closedO_sound h.closed hf).2 hr)
    · exact .inr (row_swB h.cap h.q1 h.q2 hf hr)
  · have hk := h.k2
    obtain ⟨n, hn⟩ : ∃ n, C.k = n + 2 := ⟨C.k - 2, by omega⟩
    have hp : 9 * x + 3 * y + z ∈ [0, 1, 3, 4, 5] := by
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
    have ha : code n (fun i => f (i + 2)) < 3 ^ (C.k - 2) := by
      rw [hn]; exact code_lt fun i hi => hf (i + 2) (by omega)
    have h1 := ht.blocks _ hp _ ha
    have h2 := allI_sound _ 2 _ h1 f fun i hi => hf i (by omega)
    have e : Nat.mul 9 ((9 * x + 3 * y + z) * 3 ^ (C.k - 2) + code n (fun i => f (i + 2))) + code 2 f = code C.m f := by
      have e1 : code C.m f = 9 * code (n + 3) (fun i => f (i + 2)) + code 2 f := by
        show code (C.k + 3) f = _; rw [code_split (C.k + 1)]; rw [hn]
      have e2 : code (n + 3) (fun i => f (i + 2)) = code n (fun i => f (i + 2)) + z * 3 ^ n + y * 3 ^ (n + 1) + x * 3 ^ (n + 2) := by
        rw [← hx, ← hy, ← hz, hn]; rfl
      rw [e1, e2, hn]
      show 9 * _ + _ = _
      rw [show n + 2 - 2 = n from rfl, Nat.pow_succ, Nat.pow_succ 3 (n + 1), Nat.pow_succ]; grind
    rw [e] at h2
    have h3 : ((C.opt.any fun j => Nat.beq j.c (code C.m f)) || C.rowT d (code C.m f)) = true := h2
    rw [Bool.or_eq_true] at h3
    rcases h3 with h3 | h3
    · left
      rw [List.any_eq_true] at h3
      obtain ⟨j, h4, h5⟩ := h3
      exact List.mem_map.mpr ⟨j, h4, Nat.eq_of_beq_eq_true h5⟩
    · exact .inr (rowT_sound h.cap hf h3)

/-- the inequalities for two page functions, with the cluster term -/
theorem all_fun (h : C.Facts) {d : Nat} (ht : C.Tests d) (f : Nat → Nat) (hf : ∀ i, i < C.m → f i < 3) :
    (∀ s, s ∈ C.sup → ∀ f' : Nat → Nat, (∀ i, i < C.m → f' i < 3) → C.IneqF d f f' ((sgn C.opt C.m d (code C.m f) (code C.m f') : Int) - 1) s)
      ∧ (d = 0 → C.DiagF f (match get C.opt (code C.m f) with | some _ => 1 | none => 0)) := by
  by_cases hm : code C.m f ∈ C.opt.map Opt.c
  · obtain ⟨e, h1⟩ := get_of_mem hm
    obtain ⟨h2, h3⟩ := get_some h1
    have h4 := ht.rows e h2
    rw [h3] at h4
    have h5 := rowO_sound h.cap h.mask hf h4
    refine ⟨h5.1, fun hd => ?_⟩
    rw [h1]; exact h5.2 hd
  · have h1 := (all_rows h ht f hf).resolve_left hm
    have h2 : get C.opt (code C.m f) = none := by
      cases h3 : get C.opt (code C.m f) with
      | none => rfl
      | some e => exact absurd (List.mem_map.mpr ⟨e, (get_some h3).1, (get_some h3).2⟩) hm
    refine ⟨fun s hs f' hf' => ?_, fun hd => ?_⟩
    · have h3 : sgn C.opt C.m d (code C.m f) (code C.m f') = 1 := by unfold sgn; rw [h2]
      rw [h3]; exact h1.1 s hs f' hf'
    · rw [h2]; exact h1.2 hd

/-! ### Types -/
/-- the cluster term -/
def Om (C : FC) (x y : Ty C.m) : Int := wcl (6 * C.m) (cno C.opt) (par C.opt) x y
/-- the bound for the diagonal -/
def qq (C : FC) (x : Ty C.m) : Int := C.u * (C.qv (rel x) : Int)
theorem qq_nonneg (x : Ty C.m) : 0 ≤ qq C x := Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
theorem qsum_nonneg (T : List (Ty C.m)) : 0 ≤ lsum (qq C) T := by
  have h := lsum_mono (L := T) (F := fun _ => 0) (G := qq C) fun x _ => qq_nonneg x
  rw [lsum_const, Int.zero_mul] at h; exact h
theorem qsum_le (T : List (Ty C.m)) : lsum (qq C) T ≤ ((C.u * 2 ^ C.w : Nat) : Int) * T.length := by
  have h := lsum_mono (L := T) (F := qq C) (G := fun _ => ((C.u * 2 ^ C.w : Nat) : Int)) fun x _ => by
    have h1 := Nat.mul_le_mul_left C.u (Nat.le_of_lt (qv_lt (C := C) (rel x)))
    unfold qq; rw [← Int.natCast_mul]; exact Int.ofNat_le.mpr h1
  rw [lsum_const] at h; exact h
theorem all_types (h : C.Facts) (H : ∀ d, 2 * d ≤ C.m → C.Tests d) {s : Nat × Nat × Nat} (hs : s ∈ C.sup) (x y : Ty C.m) :
    (s.1 : Int) * (s.2.2 + (P C x y + C.mu * Om C x y)) + s.2.1 * (qq C x + qq C y) ≤ s.1 * (C.M * (Ty.co x y : Int)) := by
  have h1 := ext_dist h.geo (s.1 * s.2.2) (s.1 * C.M) (fun x y => s.1 * (P C x y + C.mu * Om C x y) + s.2.1 * (qq C x + qq C y)) (fun x y => ?_) (fun x y hd => ?_) x y
  · rw [Int.mul_add, Int.add_assoc]; rw [Int.mul_assoc] at h1; exact h1
  · show _ = (s.1 : Int) * (P C y x + C.mu * Om C y x) + s.2.1 * (qq C y + qq C x)
    unfold Om; rw [P_symm, wcl_symm, Int.add_comm (qq C x)]
  · have h2 := (all_fun h (H _ hd) (rel x) (rel_lt x)).1 s hs (rel y) (rel_lt y)
    unfold IneqF at h2
    show (s.1 : Int) * s.2.2 + ((s.1 : Int) * (P C x y + C.mu * Om C x y) + s.2.1 * (qq C x + qq C y)) ≤ s.1 * C.M * (crel C.m (dist x y) (rel x) (rel y) : Int)
    unfold Om qq
    rw [P_eq, wcl_sgn h.opt, ← Int.add_assoc, ← Int.mul_add, Int.mul_assoc]; exact h2
theorem diag_types (h : C.Facts) (H : ∀ d, 2 * d ≤ C.m → C.Tests d) (x : Ty C.m) : P C x x + C.mu * Om C x x ≤ qq C x := by
  have h1 := (all_fun h (H 0 (by omega)) (rel x) (rel_lt x)).2 rfl
  have e0 : dist x x = 0 := by unfold dist; rw [ite_eq_left (Nat.le_refl _)]; omega
  unfold DiagF at h1
  rw [P_eq, e0]
  have e1 : Om C x x = (match get C.opt (code C.m (rel x)) with | some _ => 1 | none => 0) := by
    unfold Om wcl
    cases h2 : get C.opt (code C.m (rel x)) with
    | none => rw [ite_eq_right (by rw [cno_none h2]; omega)]
    | some e =>
      obtain ⟨k1, _⟩ := cno_some h2
      obtain ⟨g1, l1⟩ := h.opt e (get_some h2).1
      have hx := x.g.isLt
      have t1 : (x.g.val + C.m - e.g) % C.m < C.m := Nat.mod_lt _ (by omega)
      rw [ite_eq_left (by rw [k1]; omega), ite_eq_left rfl]
  rw [e1]; exact h1

/-- The bound for a list of `n` types for which the cluster term is not negative; `Q` is the sum of the bounds for the diagonal. -/
theorem list_bound (h : C.Facts) (H : ∀ d, 2 * d ≤ C.m → C.Tests d) (T : List (Ty C.m)) (hT : 0 ≤ dsum (Om C) T) {s : Nat × Nat × Nat} (hs : s ∈ C.sup) :
    (s.1 : Int) * (s.2.2 * ((T.length : Int) * T.length - T.length)) + (2 * (s.2.1 * ((T.length : Int) - 1)) - s.1) * lsum (qq C) T ≤ 2 * (s.1 * (C.M * pairs (fun x y => (Ty.co x y : Int)) T)) := by
  have h1 := pairs_mono' (L := T) fun x _ y _ => all_types h H hs x y
  have e1 : pairs (fun x y : Ty C.m => (s.1 : Int) * (s.2.2 + (P C x y + C.mu * Om C x y)) + s.2.1 * (qq C x + qq C y)) T
      = s.1 * (pairs (fun _ _ => (s.2.2 : Int)) T + pairs (fun x y => P C x y + C.mu * Om C x y) T) + s.2.1 * (((T.length : Int) - 1) * lsum (qq C) T) := by
    rw [pairs_add (fun x y : Ty C.m => (s.1 : Int) * (s.2.2 + (P C x y + C.mu * Om C x y))), pairs_smul, pairs_smul, pairs_two, pairs_add (fun _ _ : Ty C.m => (s.2.2 : Int))]
  rw [e1, pairs_smul, pairs_smul] at h1
  have h2 := pairs_const (s.2.2 : Int) T
  have sym : ∀ x y : Ty C.m, P C x y + C.mu * Om C x y = P C y x + C.mu * Om C y x := fun x y => by unfold Om; rw [P_symm, wcl_symm]
  have h3 := dsum_eq_pairs (fun x y : Ty C.m => P C x y + C.mu * Om C x y) sym T
  rw [dsum_add (P C), dsum_smul] at h3
  have h4 := dsum_P (C := C) T
  have h5 : 0 ≤ (C.mu : Int) * dsum (Om C) T := Int.mul_nonneg (Int.natCast_nonneg _) hT
  have h6 := lsum_mono (L := T) fun x _ => diag_types h H x
  generalize pairs (fun _ _ => (s.2.2 : Int)) T = A at *
  generalize pairs (fun x y : Ty C.m => P C x y + C.mu * Om C x y) T = B at *
  generalize lsum (fun x : Ty C.m => P C x x + C.mu * Om C x x) T = D at *
  generalize lsum (qq C) T = Q at *
  generalize pairs (fun x y : Ty C.m => (Ty.co x y : Int)) T = c at *
  generalize (T.length : Int) = n at *
  have h7 : -Q ≤ 2 * B := by omega
  have h8 : (s.1 : Int) * -Q ≤ s.1 * (2 * B) := Int.mul_le_mul_of_nonneg_left h7 (Int.natCast_nonneg _)
  have e2 : (s.1 : Int) * (2 * B) = 2 * (s.1 * B) := by grind
  have e3 : (s.1 : Int) * (A + B) = s.1 * A + s.1 * B := Int.mul_add _ _ _
  have e4 : (s.1 : Int) * (s.2.2 * (n * n - n)) = 2 * (s.1 * A) := by rw [← h2]; grind
  have e5 : (2 * ((s.2.1 : Int) * (n - 1)) - s.1) * Q = 2 * (s.2.1 * ((n - 1) * Q)) + s.1 * -Q := by grind
  rw [e4, e5]
  rw [e3] at h1
  rw [e2] at h8
  omega
end FC
end BookCrossing.Cyclic
