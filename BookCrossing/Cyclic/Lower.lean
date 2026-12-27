import BookCrossing.Cyclic.Sound
import BookCrossing.Check.Drawing
/-! Permutations of the pages, and the lower bound for drawings that follows from a certificate. -/
namespace BookCrossing.Cyclic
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
  have hm : 0 < C.m := by show 0 < C.k + 3; omega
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

end CC
end BookCrossing.Cyclic
