import BookCrossing.Weighted.Sound
import BookCrossing.Check.Drawing
/-! Permutations of the pages, and the lower bound for drawings that follows from a certificate. -/
namespace BookCrossing.Weighted
open BookCrossing.Cyclic
open BookCrossing BookCrossing.Check
open BookCrossing.Num (sumN sumN_congr)

/-! ### Permutations of the pages -/
def swA : Nat → Nat
  | 0 => 1
  | 1 => 0
  | x + 2 => x + 2
def swB : Nat → Nat
  | 1 => 2
  | 2 => 1
  | x => x
theorem swA_lt {x : Nat} (h : x < 3) : swA x < 3 := match x, h with | 0, _ | 1, _ | 2, _ => by decide
theorem swB_lt {x : Nat} (h : x < 3) : swB x < 3 := match x, h with | 0, _ | 1, _ | 2, _ => by decide
theorem swA_eq {x q : Nat} (h : x < 3) (hq : q < 3) : (swA x == q) = (x == swA q) := by
  match x, h, q, hq with
  | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ => rfl
theorem swB_eq {x q : Nat} (h : x < 3) (hq : q < 3) : (swB x == q) = (x == swB q) := by
  match x, h, q, hq with
  | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ => rfl
theorem swA_inj {x y : Nat} (h : x < 3) (hy : y < 3) : (swA x == swA y) = (x == y) := by
  match x, h, y, hy with
  | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ => rfl
theorem swB_inj {x y : Nat} (h : x < 3) (hy : y < 3) : (swB x == swB y) = (x == y) := by
  match x, h, y, hy with
  | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ => rfl

variable {b m : Nat}
theorem tv_swA {f : Nat → Nat} (hf : ∀ i, i < m → f i < 3) (A : Nat) {q : Nat} (hq : q < 3) : tv b m A (fun i => swA (f i)) q = tv b m A f (swA q) :=
  fld_congr b m A _ _ fun i hi => swA_eq (hf i hi) hq
theorem tv_swB {f : Nat → Nat} (hf : ∀ i, i < m → f i < 3) (A : Nat) {q : Nat} (hq : q < 3) : tv b m A (fun i => swB (f i)) q = tv b m A f (swB q) :=
  fld_congr b m A _ _ fun i hi => swB_eq (hf i hi) hq
theorem formT_swA {f f' : Nat → Nat} (hf : ∀ i, i < m → f i < 3) (hf' : ∀ i, i < m → f' i < 3) (t : It) :
    formT b m (fun i => swA (f i)) (fun i => swA (f' i)) t = formT b m f f' t := by
  have h : ∀ (f : Nat → Nat), (∀ i, i < m → f i < 3) → ∀ A, vT b m t.o A (fun i => swA (f i)) = vT b m t.o A f := by
    intro f hf A
    unfold vT
    rw [tv_swA hf A (by decide), tv_swA hf A (by decide), tv_swA hf A (by decide)]
    show (tv b m A f 1 : Int) + ((tv b m A f 0 : Int) + (tv b m A f 2 : Int)) - 3 * (t.o : Int) = _
    omega
  unfold formT; rw [h f hf, h f' hf']
theorem formT_swB {f f' : Nat → Nat} (hf : ∀ i, i < m → f i < 3) (hf' : ∀ i, i < m → f' i < 3) (t : It) :
    formT b m (fun i => swB (f i)) (fun i => swB (f' i)) t = formT b m f f' t := by
  have h : ∀ (f : Nat → Nat), (∀ i, i < m → f i < 3) → ∀ A, vT b m t.o A (fun i => swB (f i)) = vT b m t.o A f := by
    intro f hf A
    unfold vT
    rw [tv_swB hf A (by decide), tv_swB hf A (by decide), tv_swB hf A (by decide)]
    show (tv b m A f 0 : Int) + ((tv b m A f 2 : Int) + (tv b m A f 1 : Int)) - 3 * (t.o : Int) = _
    omega
  unfold formT; rw [h f hf, h f' hf']
theorem formS_swA {f f' : Nat → Nat} (hf : ∀ i, i < m → f i < 3) (hf' : ∀ i, i < m → f' i < 3) (t : It) :
    formS b m (fun i => swA (f i)) (fun i => swA (f' i)) t = formS b m f f' t := by
  unfold formS vS
  rw [tv_swA hf t.X (q := 0) (by decide), tv_swA hf t.X (q := 1) (by decide), tv_swA hf t.X (q := 2) (by decide),
    tv_swA hf' t.Y (q := 0) (by decide), tv_swA hf' t.Y (q := 1) (by decide), tv_swA hf' t.Y (q := 2) (by decide)]
  simp only [swA]
  generalize (tv b m t.X f 0 : Int) = a0; generalize (tv b m t.X f 1 : Int) = a1; generalize (tv b m t.X f 2 : Int) = a2
  generalize (tv b m t.Y f' 0 : Int) = b0; generalize (tv b m t.Y f' 1 : Int) = b1; generalize (tv b m t.Y f' 2 : Int) = b2
  generalize (t.e : Int) = e
  grind
theorem formS_swB {f f' : Nat → Nat} (hf : ∀ i, i < m → f i < 3) (hf' : ∀ i, i < m → f' i < 3) (t : It) :
    formS b m (fun i => swB (f i)) (fun i => swB (f' i)) t = formS b m f f' t := by
  unfold formS vS
  rw [tv_swB hf t.X (q := 0) (by decide), tv_swB hf t.X (q := 1) (by decide), tv_swB hf t.X (q := 2) (by decide),
    tv_swB hf' t.Y (q := 0) (by decide), tv_swB hf' t.Y (q := 1) (by decide), tv_swB hf' t.Y (q := 2) (by decide)]
  simp only [swB]
  generalize (tv b m t.X f 0 : Int) = a0; generalize (tv b m t.X f 1 : Int) = a1; generalize (tv b m t.X f 2 : Int) = a2
  generalize (tv b m t.Y f' 0 : Int) = b0; generalize (tv b m t.Y f' 1 : Int) = b1; generalize (tv b m t.Y f' 2 : Int) = b2
  generalize (t.e : Int) = e
  grind
theorem crel_perm (d : Nat) (p : Nat → Nat) (hp : ∀ {x y : Nat}, x < 3 → y < 3 → (p x == p y) = (x == y)) {f f' : Nat → Nat} (hf : ∀ i, i < m → f i < 3) (hf' : ∀ i, i < m → f' i < 3) :
    crel m d (fun i => p (f i)) (fun i => p (f' i)) = crel m d f f' := by
  apply sumN_congr; intro i hi
  apply sumN_congr; intro j hj
  rw [hp (hf i hi) (hf' j hj)]

namespace CC
variable {C : CC}
theorem ineq_swA {d : Nat} {f f' : Nat → Nat} (hf : ∀ i, i < C.m → f i < 3) (hf' : ∀ i, i < C.m → f' i < 3) (h : C.Ineq d (fun i => swA (f i)) (fun i => swA (f' i))) : C.Ineq d f f' := by
  unfold Ineq P0 at h ⊢
  rw [crel_perm d swA swA_inj hf hf', lsum_ext (formT_swA hf hf'), lsum_ext (formS_swA hf hf')] at h
  exact h
theorem ineq_swB {d : Nat} {f f' : Nat → Nat} (hf : ∀ i, i < C.m → f i < 3) (hf' : ∀ i, i < C.m → f' i < 3) (h : C.Ineq d (fun i => swB (f i)) (fun i => swB (f' i))) : C.Ineq d f f' := by
  unfold Ineq P0 at h ⊢
  rw [crel_perm d swB swB_inj hf hf', lsum_ext (formT_swB hf hf'), lsum_ext (formS_swB hf hf')] at h
  exact h

/-- the checks that are needed for the distance `d` -/
def Checks (C : CC) (d : Nat) : Prop :=
  C.check d 0 0 0 0 = true ∧
  C.check d 0 0 0 1 = true ∧
  C.check d 0 0 1 0 = true ∧
  C.check d 0 0 1 1 = true ∧
  C.check d 0 0 1 2 = true ∧
  C.check d 0 1 0 0 = true ∧
  C.check d 0 1 0 1 = true ∧
  C.check d 0 1 0 2 = true ∧
  C.check d 0 1 1 0 = true ∧
  C.check d 0 1 1 1 = true ∧
  C.check d 0 1 1 2 = true ∧
  C.check d 0 1 2 0 = true ∧
  C.check d 0 1 2 1 = true ∧
  C.check d 0 1 2 2 = true

theorem ineq_all (ho : C.Ok) {d : Nat} (hc : C.cap d = true) (hk : C.Checks d) (f f' : Nat → Nat) (hf : ∀ i, i < C.m → f i < 3) (hf' : ∀ i, i < C.m → f' i < 3) : C.Ineq d f f' := by
  obtain ⟨k0000, k0001, k0010, k0011, k0012, k0100, k0101, k0102, k0110, k0111, k0112, k0120, k0121, k0122⟩ := hk
  have three : ∀ x, x < 3 → x = 0 ∨ x = 1 ∨ x = 2 := by omega
  have m0 : C.k < C.m := by show C.k < C.k + 4; omega
  have m1 : C.k + 1 < C.m := by show C.k + 1 < C.k + 4; omega
  have m2 : C.k + 2 < C.m := by show C.k + 2 < C.k + 4; omega
  have m3 : C.k + 3 < C.m := by show C.k + 3 < C.k + 4; omega
  -- the last values are 0, 1
  have s1 : ∀ f f' : Nat → Nat, (∀ i, i < C.m → f i < 3) → (∀ i, i < C.m → f' i < 3) → f (C.k + 3) = 0 → f (C.k + 2) = 1 → C.Ineq d f f' := by
    intro f f' hf hf' h1 h2
    rcases three _ (hf _ m1) with h3 | h3 | h3 <;> rcases three _ (hf _ m0) with h4 | h4 | h4
    · exact check_sound ho hc k0100 f f' hf hf' h1 h2 h3 h4
    · exact check_sound ho hc k0101 f f' hf hf' h1 h2 h3 h4
    · exact check_sound ho hc k0102 f f' hf hf' h1 h2 h3 h4
    · exact check_sound ho hc k0110 f f' hf hf' h1 h2 h3 h4
    · exact check_sound ho hc k0111 f f' hf hf' h1 h2 h3 h4
    · exact check_sound ho hc k0112 f f' hf hf' h1 h2 h3 h4
    · exact check_sound ho hc k0120 f f' hf hf' h1 h2 h3 h4
    · exact check_sound ho hc k0121 f f' hf hf' h1 h2 h3 h4
    · exact check_sound ho hc k0122 f f' hf hf' h1 h2 h3 h4
  -- the last values are 0, 0, 1
  have s2 : ∀ f f' : Nat → Nat, (∀ i, i < C.m → f i < 3) → (∀ i, i < C.m → f' i < 3) → f (C.k + 3) = 0 → f (C.k + 2) = 0 → f (C.k + 1) = 1 → C.Ineq d f f' := by
    intro f f' hf hf' h1 h2 h3
    rcases three _ (hf _ m0) with h4 | h4 | h4
    · exact check_sound ho hc k0010 f f' hf hf' h1 h2 h3 h4
    · exact check_sound ho hc k0011 f f' hf hf' h1 h2 h3 h4
    · exact check_sound ho hc k0012 f f' hf hf' h1 h2 h3 h4
  -- the last value is 0
  have s3 : ∀ f f' : Nat → Nat, (∀ i, i < C.m → f i < 3) → (∀ i, i < C.m → f' i < 3) → f (C.k + 3) = 0 → C.Ineq d f f' := by
    intro f f' hf hf' h1
    have g : ∀ i, i < C.m → swB (f i) < 3 := fun i hi => swB_lt (hf i hi)
    have g' : ∀ i, i < C.m → swB (f' i) < 3 := fun i hi => swB_lt (hf' i hi)
    have b1 : swB (f (C.k + 3)) = 0 := by rw [h1]; rfl
    rcases three _ (hf _ m2) with h2 | h2 | h2
    · have b2 : swB (f (C.k + 2)) = 0 := by rw [h2]; rfl
      rcases three _ (hf _ m1) with h3 | h3 | h3
      · have b3 : swB (f (C.k + 1)) = 0 := by rw [h3]; rfl
        rcases three _ (hf _ m0) with h4 | h4 | h4
        · exact check_sound ho hc k0000 f f' hf hf' h1 h2 h3 h4
        · exact check_sound ho hc k0001 f f' hf hf' h1 h2 h3 h4
        · have b4 : swB (f C.k) = 1 := by rw [h4]; rfl
          exact ineq_swB hf hf' (check_sound ho hc k0001 _ _ g g' b1 b2 b3 b4)
      · exact s2 f f' hf hf' h1 h2 h3
      · have b3 : swB (f (C.k + 1)) = 1 := by rw [h3]; rfl
        exact ineq_swB hf hf' (s2 _ _ g g' b1 b2 b3)
    · exact s1 f f' hf hf' h1 h2
    · have b2 : swB (f (C.k + 2)) = 1 := by rw [h2]; rfl
      exact ineq_swB hf hf' (s1 _ _ g g' b1 b2)
  have s4 : ∀ f f' : Nat → Nat, (∀ i, i < C.m → f i < 3) → (∀ i, i < C.m → f' i < 3) → f (C.k + 3) = 1 → C.Ineq d f f' := by
    intro f f' hf hf' h1
    refine ineq_swA hf hf' (s3 _ _ (fun i hi => swA_lt (hf i hi)) (fun i hi => swA_lt (hf' i hi)) ?_)
    show swA (f (C.k + 3)) = 0; rw [h1]; rfl
  rcases three _ (hf _ m3) with h1 | h1 | h1
  · exact s3 f f' hf hf' h1
  · exact s4 f f' hf hf' h1
  · refine ineq_swB hf hf' (s4 _ _ (fun i hi => swB_lt (hf i hi)) (fun i hi => swB_lt (hf' i hi)) ?_)
    show swB (f (C.k + 3)) = 1; rw [h1]; rfl

/-! ### Small entries -/
theorem below_sound (b n : Nat) (s : Nat → Bool) : ∀ (d x : Nat), below b n d x = true → res b d x s < n
  | 0, x, h => Nat.le_of_ble_eq_true h
  | d + 1, x, h => by
    have h' : (below b n d (x % cut b d) && below b n d (x / cut b d)) = true := h
    rw [Bool.and_eq_true] at h'
    show (bif s d then res b d (x / 2 ^ (b * 2 ^ d)) s else res b d (x % 2 ^ (b * 2 ^ d)) s) < n
    cases s d
    · exact below_sound b n s d _ h'.1
    · exact below_sound b n s d _ h'.2
theorem okTab_sound {o x : Nat} (h : C.okTab o x = true) : x < Z C.b C.m ∧ ∀ s, fld C.b C.m x s < 2 * o := by
  have h' : (Nat.blt x (cut C.b C.m) && below C.b (2 * o) C.m x) = true := h
  rw [Bool.and_eq_true] at h'
  have h1 : x < Z C.b C.m := Nat.le_of_ble_eq_true h'.1
  exact ⟨h1, fun s => by rw [← res_eq C.b C.m x s h1]; exact below_sound _ _ s _ _ h'.2⟩
/-- all tables of a function -/
def okFn (C : CC) (φ : CFn) : Prop := ∀ r, r < C.m → C.okTab φ.o (φ.lit r) = true
theorem ok_its {R K : List CFn} (hR : ∀ φ, φ ∈ R → C.okFn φ) (hK : ∀ φ, φ ∈ K → C.okTab φ.o (φ.lit 0) = true) (d : Nat) : ∀ t, t ∈ C.its R K 0 d → Good C.b C.m t := by
  intro t ht
  have hm : 0 < C.m := by show 0 < C.k + 4; omega
  unfold its at ht
  rw [List.mem_append, List.mem_flatMap, List.mem_map] at ht
  rcases ht with ⟨φ, h1, h2⟩ | ⟨φ, h1, h2⟩
  · rw [List.mem_map] at h2
    obtain ⟨r, _, h3⟩ := h2
    have a := okTab_sound (hR φ h1 ((r + 0) % C.m) (Nat.mod_lt _ hm))
    have b := okTab_sound (hR φ h1 ((r + d) % C.m) (Nat.mod_lt _ hm))
    subst h3; exact ⟨a.1, b.1, a.2, b.2⟩
  · have a := okTab_sound (hK φ h1)
    subst h2; exact ⟨a.1, a.1, a.2, a.2⟩
theorem ok_of (h1 : ∀ φ, φ ∈ C.rT → C.okFn φ) (h2 : ∀ φ, φ ∈ C.rS → C.okFn φ) (h3 : ∀ φ, φ ∈ C.kT → C.okTab φ.o (φ.lit 0) = true) (h4 : ∀ φ, φ ∈ C.kS → C.okTab φ.o (φ.lit 0) = true) : C.Ok :=
  fun d => ⟨ok_its h1 h3 d, ok_its h2 h4 d⟩

/-! ### The lower bound -/
theorem all_pairs (ho : C.Ok) (hG : Geo C.m) (H : ∀ d, 2 * d ≤ C.m → C.cap d = true ∧ C.Checks d) (x y : Ty C.m) : (C.lam : Int) + C.P x y ≤ C.M * (Ty.co x y : Int) := by
  refine ext_dist hG C.lam C.M C.P P_symm (fun x y h => ?_) x y
  obtain ⟨hc, hk⟩ := H _ h
  rw [P_eq]
  exact ineq_all ho hc hk (rel x) (rel y) (rel_lt x) (rel_lt y)

/-- `a n² ≤ 2 b c + b s n` for every drawing with `c` crossings, if `lam = a μ` and `M = b μ`; `s` bounds the self-crossing numbers. -/
theorem plain_lower (C : CC) (a b μ s : Nat) (hl : C.lam = a * μ) (hM : C.M = b * μ) (hμ : 0 < μ) (ho : C.Ok) (hG : Geo C.m)
    (H : ∀ d, 2 * d ≤ C.m → C.cap d = true ∧ C.Checks d) (hs : ∀ g : Fin C.m, selfMax C.m g.val ≤ s)
    (n : Nat) (D : BookDrawing C.m n 3) : a * (n * n) ≤ 2 * b * crossings D + b * s * n := by
  have hm : 0 < C.m := by show 0 < C.k + 4; omega
  obtain ⟨T, h1, h2⟩ := exists_types hm s (fun x => Nat.le_trans (co_self_le x) (hs x.g)) n D
  have h3 := quad_bound (all_pairs ho hG H) T
  rw [h1, hl, hM] at h3
  generalize dsum (fun x y : Ty C.m => (Ty.co x y : Int)) T = S at *
  have pos : (0 : Int) < μ := by omega
  have h4 : (μ : Int) * (a * (n * n)) ≤ μ * (b * S) := by
    have e1 : ((a * μ : Nat) : Int) * ((n : Int) * n) = μ * (a * (n * n)) := by rw [Int.natCast_mul]; grind
    have e2 : ((b * μ : Nat) : Int) * S = μ * (b * S) := by rw [Int.natCast_mul]; grind
    rw [e1, e2] at h3; exact h3
  have h5 := Int.le_of_mul_le_mul_left h4 pos
  have h6 : (b : Int) * S ≤ b * (2 * crossings D + s * n) := Int.mul_le_mul_of_nonneg_left h2 (Int.natCast_nonneg b)
  have h7 : ((a * (n * n) : Nat) : Int) ≤ ((2 * b * crossings D + b * s * n : Nat) : Int) := by
    simp only [Int.natCast_mul, Int.natCast_add]
    have e : (b : Int) * (2 * crossings D + s * n) = 2 * b * crossings D + b * s * n := by grind
    rw [e] at h6
    exact Int.le_trans h5 h6
  exact Int.ofNat_le.mp h7
end CC
end BookCrossing.Weighted
