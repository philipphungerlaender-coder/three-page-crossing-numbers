import BookCrossing.Cyclic.Digits
import BookCrossing.Cyclic.Border
/-! Words in two transpositions of the pages, and the reversed order of two b-vertices in the same gap. -/
namespace BookCrossing.Cyclic
open BookCrossing BookCrossing.Check
open BookCrossing.Num (K sumN sumN_congr sumN_comm)

/-- a word in the transpositions of the pages 0, 1 (`true`) and 1, 2 (`false`) -/
def act : List Bool → Nat → Nat
  | [], x => x
  | true :: w, x => act w (swA x)
  | false :: w, x => act w (swB x)
theorem act_lt : ∀ (w : List Bool) {x : Nat}, x < 3 → act w x < 3
  | [], _, h => h
  | true :: w, _, h => act_lt w (swA_lt h)
  | false :: w, _, h => act_lt w (swB_lt h)
theorem act_inj : ∀ (w : List Bool) {x y : Nat}, x < 3 → y < 3 → (act w x == act w y) = (x == y)
  | [], _, _, _, _ => rfl
  | true :: w, _, _, h, h' => (act_inj w (swA_lt h) (swA_lt h')).trans (swA_inj h h')
  | false :: w, _, _, h, h' => (act_inj w (swB_lt h) (swB_lt h')).trans (swB_inj h h')

variable {m : Nat}
theorem crel_act (w : List Bool) (d : Nat) {f f' : Nat → Nat} (hf : ∀ i, i < m → f i < 3) (hf' : ∀ i, i < m → f' i < 3) :
    crel m d (fun i => act w (f i)) (fun i => act w (f' i)) = crel m d f f' := crel_perm d (act w) (act_inj w) hf hf'
theorem crel_congr (d : Nat) {f g f' g' : Nat → Nat} (h : ∀ i, i < m → f i = g i) (h' : ∀ i, i < m → f' i = g' i) : crel m d f f' = crel m d g g' := by
  apply sumN_congr; intro i hi
  apply sumN_congr; intro j hj
  rw [h i hi, h' j hj]
/-- two b-vertices in the same gap in the other order -/
theorem crel_rev (f f' : Nat → Nat) : crel m m f f' = crel m 0 f' f := by
  unfold crel
  rw [sumN_comm]
  apply sumN_congr; intro j hj
  apply sumN_congr; intro i hi
  have e : X m m i j = X m 0 j i := by
    unfold X
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt hj, Nat.zero_add, Nat.mod_eq_of_lt hi]; exact K_wrap1 m 0 i j hi
  rw [e, show (f i == f' j) = (f' j == f i) from BEq.comm]

theorem vT_congr (b o A : Nat) {f g : Nat → Nat} (h : ∀ i, i < m → f i = g i) : vT b m o A f = vT b m o A g := by
  have e : ∀ q, tv b m A f q = tv b m A g q := fun q => fld_congr b m A _ _ fun i hi => by simp only [part, h i hi]
  unfold vT; rw [e, e, e]
theorem vS_congr (b A : Nat) {f g : Nat → Nat} (h : ∀ i, i < m → f i = g i) (p q : Nat) : vS b m A f p q = vS b m A g p q := by
  have e : ∀ q, tv b m A f q = tv b m A g q := fun q => fld_congr b m A _ _ fun i hi => by simp only [part, h i hi]
  unfold vS; rw [e, e]

namespace CC
variable {C : CC}
theorem P0_congr (d : Nat) {f g f' g' : Nat → Nat} (h : ∀ i, i < C.m → f i = g i) (h' : ∀ i, i < C.m → f' i = g' i) : C.P0 d f f' = C.P0 d g g' := by
  unfold P0
  congr 1
  · apply lsum_ext; intro t; unfold formT; rw [vT_congr _ _ _ h, vT_congr _ _ _ h']
  · apply lsum_ext; intro t; unfold formS; simp only [vS_congr _ _ h, vS_congr _ _ h']
theorem P0_act (d : Nat) : ∀ (w : List Bool) {f f' : Nat → Nat}, (∀ i, i < C.m → f i < 3) → (∀ i, i < C.m → f' i < 3) →
    C.P0 d (fun i => act w (f i)) (fun i => act w (f' i)) = C.P0 d f f'
  | [], _, _, _, _ => rfl
  | true :: w, f, f', hf, hf' => by
    refine (P0_act d w (f := fun i => swA (f i)) (f' := fun i => swA (f' i)) (fun i hi => swA_lt (hf i hi)) fun i hi => swA_lt (hf' i hi)).trans ?_
    unfold P0; rw [lsum_ext (formT_swA hf hf'), lsum_ext (formS_swA hf hf')]
  | false :: w, f, f', hf, hf' => by
    refine (P0_act d w (f := fun i => swB (f i)) (f' := fun i => swB (f' i)) (fun i hi => swB_lt (hf i hi)) fun i hi => swB_lt (hf' i hi)).trans ?_
    unfold P0; rw [lsum_ext (formT_swB hf hf'), lsum_ext (formS_swB hf hf')]
theorem its_full (R K : List CFn) : C.its R K 0 C.m = C.its R K 0 0 := by
  unfold its; simp only [Nat.add_mod_right, Nat.add_zero]
theorem P0_full (f f' : Nat → Nat) : C.P0 C.m f f' = C.P0 0 f f' := by
  unfold P0 iT iS; rw [its_full, its_full]
theorem val_congr (φ : CFn) {f g : Nat → Nat} (h : ∀ i, i < C.m → f i = g i) : C.val φ f = C.val φ g := vT_congr _ _ _ h
theorem lin_congr {f g : Nat → Nat} (h : ∀ i, i < C.m → f i = g i) : ∀ (K : List CFn) (L : List Int), C.lin f K L = C.lin g K L
  | [], L => by cases L <;> rfl
  | φ :: K, [] => rfl
  | φ :: K, a :: L => by simp only [lin]; rw [val_congr φ h, lin_congr h K L]
/-! ### Values are invariant under permutations of the pages -/
theorem val_swA (φ : CFn) {f : Nat → Nat} (hf : ∀ i, i < C.m → f i < 3) : C.val φ (fun i => swA (f i)) = C.val φ f := by
  unfold val vT
  rw [tv_swA hf _ (by decide), tv_swA hf _ (by decide), tv_swA hf _ (by decide)]
  show (tv C.b C.m (φ.lit 0) f 1 : Int) + ((tv C.b C.m (φ.lit 0) f 0 : Int) + (tv C.b C.m (φ.lit 0) f 2 : Int)) - 3 * (φ.o : Int) = _
  omega
theorem val_swB (φ : CFn) {f : Nat → Nat} (hf : ∀ i, i < C.m → f i < 3) : C.val φ (fun i => swB (f i)) = C.val φ f := by
  unfold val vT
  rw [tv_swB hf _ (by decide), tv_swB hf _ (by decide), tv_swB hf _ (by decide)]
  show (tv C.b C.m (φ.lit 0) f 0 : Int) + ((tv C.b C.m (φ.lit 0) f 2 : Int) + (tv C.b C.m (φ.lit 0) f 1 : Int)) - 3 * (φ.o : Int) = _
  omega
theorem lin_swA {f : Nat → Nat} (hf : ∀ i, i < C.m → f i < 3) : ∀ (K : List CFn) (L : List Int), C.lin (fun i => swA (f i)) K L = C.lin f K L
  | [], L => by cases L <;> rfl
  | φ :: K, [] => rfl
  | φ :: K, a :: L => by simp only [lin]; rw [val_swA φ hf, lin_swA hf K L]
theorem lin_swB {f : Nat → Nat} (hf : ∀ i, i < C.m → f i < 3) : ∀ (K : List CFn) (L : List Int), C.lin (fun i => swB (f i)) K L = C.lin f K L
  | [], L => by cases L <;> rfl
  | φ :: K, [] => rfl
  | φ :: K, a :: L => by simp only [lin]; rw [val_swB φ hf, lin_swB hf K L]
end CC

/-- If a property is invariant under permutations of the pages, it suffices to check five patterns of the last three values. -/
theorem five_patterns (k : Nat) (R : (Nat → Nat) → Prop) (hA : ∀ f : Nat → Nat, (∀ i, i < k + 3 → f i < 3) → R (fun i => swA (f i)) → R f)
    (hB : ∀ f : Nat → Nat, (∀ i, i < k + 3 → f i < 3) → R (fun i => swB (f i)) → R f)
    (H : ∀ x y z, (x, y, z) ∈ [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (0, 1, 2)] → ∀ f : Nat → Nat, (∀ i, i < k + 3 → f i < 3) → f (k + 2) = x → f (k + 1) = y → f k = z → R f) :
    ∀ f : Nat → Nat, (∀ i, i < k + 3 → f i < 3) → R f := by
  have three : ∀ x, x < 3 → x = 0 ∨ x = 1 ∨ x = 2 := by omega
  have s1 : ∀ f : Nat → Nat, (∀ i, i < k + 3 → f i < 3) → f (k + 2) = 0 → f (k + 1) = 1 → R f := by
    intro f hf hx hy
    rcases three _ (hf k (by omega)) with hz | hz | hz
    · exact H 0 1 0 (by simp) f hf hx hy hz
    · exact H 0 1 1 (by simp) f hf hx hy hz
    · exact H 0 1 2 (by simp) f hf hx hy hz
  have s2 : ∀ f : Nat → Nat, (∀ i, i < k + 3 → f i < 3) → f (k + 2) = 0 → R f := by
    intro f hf hx
    rcases three _ (hf (k + 1) (by omega)) with hy | hy | hy
    · rcases three _ (hf k (by omega)) with hz | hz | hz
      · exact H 0 0 0 (by simp) f hf hx hy hz
      · exact H 0 0 1 (by simp) f hf hx hy hz
      · refine hB f hf (H 0 0 1 (by simp) _ (fun i hi => swB_lt (hf i hi)) ?_ ?_ ?_)
        · show swB (f (k + 2)) = 0; rw [hx]; rfl
        · show swB (f (k + 1)) = 0; rw [hy]; rfl
        · show swB (f k) = 1; rw [hz]; rfl
    · exact s1 f hf hx hy
    · refine hB f hf (s1 _ (fun i hi => swB_lt (hf i hi)) ?_ ?_)
      · show swB (f (k + 2)) = 0; rw [hx]; rfl
      · show swB (f (k + 1)) = 1; rw [hy]; rfl
  have s3 : ∀ f : Nat → Nat, (∀ i, i < k + 3 → f i < 3) → f (k + 2) = 1 → R f := by
    intro f hf hx
    refine hA f hf (s2 _ (fun i hi => swA_lt (hf i hi)) ?_)
    show swA (f (k + 2)) = 0; rw [hx]; rfl
  intro f hf
  rcases three _ (hf (k + 2) (by omega)) with hx | hx | hx
  · exact s2 f hf hx
  · exact s3 f hf hx
  · refine hB f hf (s3 _ (fun i hi => swB_lt (hf i hi)) ?_)
    show swB (f (k + 2)) = 1; rw [hx]; rfl
end BookCrossing.Cyclic
