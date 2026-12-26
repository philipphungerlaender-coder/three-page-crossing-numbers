import BookCrossing.Near.Cyc
import BookCrossing.Near.Basic
/-!
# Vertices in the middle of their class
-/
namespace BookCrossing.Struct
open BookCrossing

section
variable {n : Nat} {p : Fin n → Prop}
theorem exists_max (r : Fin n → Nat) (B : Nat) (hB : ∀ i, r i ≤ B) (h : ∃ i, p i) : ∃ i, p i ∧ ∀ j, p j → r j ≤ r i := by
  obtain ⟨i, hi, h1⟩ := exists_min (p := p) (fun i => B - r i) h
  refine ⟨i, hi, fun j hj => ?_⟩
  have := h1 j hj
  have := hB i
  have := hB j
  omega
/-- at most `k` elements of a class have less than `k` elements of the class before them -/
theorem rank_low (r : Fin n → Nat) (hr : ∀ i j, r i = r j → i = j) (B : Nat) (hB : ∀ i, r i ≤ B) (k : Nat) :
    cn (fun i => p i ∧ cn (fun j => p j ∧ r j < r i) < k) ≤ k := by
  refine Classical.byContradiction fun h => ?_
  have h : k < cn (fun i => p i ∧ cn (fun j => p j ∧ r j < r i) < k) := Nat.lt_of_not_le h
  obtain ⟨i, hi, hmax⟩ := exists_max r B hB (cn_exists (Nat.lt_of_le_of_lt (Nat.zero_le _) h))
  have h1 := cn_split (fun i => p i ∧ cn (fun j => p j ∧ r j < r i) < k) fun j => j = i
  have h2 : cn (fun j => (p j ∧ cn (fun l => p l ∧ r l < r j) < k) ∧ j = i) ≤ 1 := by
    rw [← cn_eq i]; exact cn_mono fun j hj => hj.2
  have h3 : cn (fun j => (p j ∧ cn (fun l => p l ∧ r l < r j) < k) ∧ ¬ j = i) ≤ cn (fun j => p j ∧ r j < r i) := by
    refine cn_mono fun j hj => ⟨hj.1.1, Nat.lt_of_le_of_ne (hmax j hj.1) fun e => hj.2 (hr _ _ e)⟩
  have h4 := hi.2
  omega
end

section
variable {m n : Nat}
/-- `x` is in the middle of its class seen from `z`: at least one 24th of all indices lie in the class before it, and also after it -/
def Mid (f : Fin m → Nat) (c : Fin m → Nat) (z : Nat) (x : Fin m) : Prop :=
  m ≤ 24 * cn (fun x' => c x' = c x ∧ Cyc z (f x') (f x)) ∧ m ≤ 24 * cn (fun x' => c x' = c x ∧ Cyc z (f x) (f x'))
theorem not_mid (f : Fin m → Nat) (hf : ∀ i j, f i = f j → i = j) (c : Fin m → Nat) (z : Nat) (hz : ∀ i, f i ≠ z) (q : Nat) :
    24 * cn (fun x => c x = q ∧ ¬ Mid f c z x) ≤ 2 * (m + 23) := by
  let Z := sumFin m f + z + 1
  have hfZ : ∀ i, f i < Z := fun i => by have := single_le f i; show f i < sumFin m f + z + 1; omega
  have hzZ : z < Z := by show z < sumFin m f + z + 1; omega
  let r := fun i => turn Z z (f i)
  have hr : ∀ i j, r i = r j → i = j := fun i j h => hf i j (turn_inj hzZ (hfZ i) (hfZ j) h)
  have hB : ∀ i, r i ≤ Z := fun i => Nat.le_of_lt (turn_lt hzZ (hfZ i))
  let r' := fun i => Z - r i
  have hr' : ∀ i j, r' i = r' j → i = j := fun i j h => hr i j (by
    have h : Z - r i = Z - r j := h
    have := hB i
    have := hB j
    omega)
  have e1 : ∀ i j, r i < r j ↔ Cyc z (f i) (f j) := fun i j => turn_lt_iff hzZ (hfZ i) (hfZ j) (hz i)
  have e2 : ∀ i j, r' i < r' j ↔ Cyc z (f j) (f i) := fun i j => by
    rw [← e1]
    show Z - r i < Z - r j ↔ _
    have := turn_lt hzZ (hfZ i)
    have := turn_lt hzZ (hfZ j)
    show Z - turn Z z (f i) < Z - turn Z z (f j) ↔ turn Z z (f j) < turn Z z (f i)
    omega
  let k := (m + 23) / 24
  have h1 := rank_low (p := fun x => c x = q) r hr Z hB k
  have h2 := rank_low (p := fun x => c x = q) r' hr' Z (fun i => Nat.sub_le _ _) k
  have h3 : cn (fun x => c x = q ∧ ¬ Mid f c z x) ≤
      cn (fun x => (c x = q ∧ cn (fun x' => c x' = q ∧ r x' < r x) < k) ∨ (c x = q ∧ cn (fun x' => c x' = q ∧ r' x' < r' x) < k)) := by
    refine cn_mono fun x hx => ?_
    refine Classical.byContradiction fun hn => hx.2 ?_
    have a1 : ¬ cn (fun x' => c x' = q ∧ r x' < r x) < k := fun h => hn (Or.inl ⟨hx.1, h⟩)
    have a2 : ¬ cn (fun x' => c x' = q ∧ r' x' < r' x) < k := fun h => hn (Or.inr ⟨hx.1, h⟩)
    have b1 : cn (fun x' => c x' = q ∧ r x' < r x) = cn (fun x' => c x' = c x ∧ Cyc z (f x') (f x)) := cn_congr fun x' => by rw [e1, hx.1]
    have b2 : cn (fun x' => c x' = q ∧ r' x' < r' x) = cn (fun x' => c x' = c x ∧ Cyc z (f x) (f x')) := cn_congr fun x' => by rw [e2, hx.1]
    rw [b1] at a1
    rw [b2] at a2
    have hk : m ≤ 24 * k := by show m ≤ 24 * ((m + 23) / 24); omega
    exact ⟨by omega, by omega⟩
  have h4 := cn_or (fun x => c x = q ∧ cn (fun x' => c x' = q ∧ r x' < r x) < k) (fun x => c x = q ∧ cn (fun x' => c x' = q ∧ r' x' < r' x) < k)
  have h5 : 24 * k ≤ m + 23 := by show 24 * ((m + 23) / 24) ≤ m + 23; omega
  omega
/-- an index with the property `p` where `F` is not much larger than its mean value -/
theorem choose {n : Nat} {p : Fin n → Prop} (F : Fin n → Nat) {k : Nat} (hp : n ≤ k * cn p) (hn : 0 < n) : ∃ i, p i ∧ n * F i ≤ k * sumFin n F := by
  refine Classical.byContradiction fun h => ?_
  have h1 : ∀ i, p i → k * sumFin n F + 1 ≤ n * F i := fun i hi => Nat.lt_of_not_le fun h2 => h ⟨i, hi, h2⟩
  have h2 := sum_ge (fun i => n * F i) (k * sumFin n F + 1) h1
  rw [sum_mul] at h2
  have h3 := Nat.mul_le_mul_right (sumFin n F) hp
  have h4 : cn p * (k * sumFin n F + 1) = k * cn p * sumFin n F + cn p := by grind
  have h5 : cn p = 0 := by omega
  rw [h5] at hp
  omega
end
end BookCrossing.Struct
