import BookCrossing.Cyclic.Words
/-! Checks that leave out the partitions of a list. -/
namespace BookCrossing.Cyclic
open BookCrossing BookCrossing.Check
open BookCrossing.Num (okN okN_one)

theorem swA_swA {x : Nat} (h : x < 3) : swA (swA x) = x := match x, h with | 0, _ | 1, _ | 2, _ => rfl
theorem swB_swB {x : Nat} (h : x < 3) : swB (swB x) = x := match x, h with | 0, _ | 1, _ | 2, _ => rfl

namespace CC
variable (C : CC)
/-- index of a partition of the last three a-vertices -/
def top3 (x y z : Nat) : Nat := Nat.add (Nat.mul z (Nat.pow 3 C.k)) (Nat.add (Nat.mul y (Nat.pow 3 (Nat.add C.k 1))) (Nat.mul x (Nat.pow 3 (Nat.add C.k 2))))
/-- check for the distance `d` and all partitions at the first vertex whose last three values are `x`, `y`, `z`, except the ones whose index is in the list `L` -/
noncomputable def checkX (L : List Nat) (d x y z : Nat) : Bool :=
  all3C (fun i a b c => or (okN C.top (Nat.add a (Nat.add b (Nat.add c (C.stat d))))) (L.any fun j => Nat.beq j i)) C.k (C.top3 x y z)
    (sub3 0 x y z (C.leaf d 0 1 2)) (sub3 1 x y z (C.leaf d 1 0 2)) (sub3 2 x y z (C.leaf d 2 0 1))
/-- the checks that are needed for the distance `d` -/
def ChecksX (L : List Nat) (d : Nat) : Prop :=
  C.checkX L d 0 0 0 = true ∧ C.checkX L d 0 0 1 = true ∧ C.checkX L d 0 1 0 = true ∧ C.checkX L d 0 1 1 = true ∧ C.checkX L d 0 1 2 = true
/-- the list is closed under permutations of the pages -/
def closed (L : List Nat) : Bool := L.all fun c => and (L.any fun j => Nat.beq j (code C.m fun i => swA (uncode c i))) (L.any fun j => Nat.beq j (code C.m fun i => swB (uncode c i)))

variable {C}
theorem ineq_of_row (ho : C.Ok) {d : Nat} (hc : C.cap d = true) (f f' : Nat → Nat) (hf : ∀ i, i < C.m → f i < 3) (hf' : ∀ i, i < C.m → f' i < 3) (h : okN C.top (C.row d f) = true) : C.Ineq d f f' := by
  rw [row_eq ho hc] at h
  have h3 : 2 ^ C.c ≤ C.D d f f' := okN_one (c := C.c) (D_local d f) (fun f' => D_lt ho hc f f' hf) h f' hf'
  have h4 := D_int ho hc f f' hf
  have h5 : ((2 ^ C.c : Nat) : Int) = 2 ^ C.c := by simp
  rw [← h5] at h4
  unfold Ineq; omega

theorem any_beq {L : List Nat} {i : Nat} (h : (L.any fun j => Nat.beq j i) = true) : i ∈ L := by
  rw [List.any_eq_true] at h
  obtain ⟨j, h1, h2⟩ := h
  rw [← Nat.eq_of_beq_eq_true h2]; exact h1

theorem code_top3 (f : Nat → Nat) : code C.m f = C.top3 (f (C.k + 2)) (f (C.k + 1)) (f C.k) + code C.k f := by
  show code C.k f + f C.k * 3 ^ C.k + f (C.k + 1) * 3 ^ (C.k + 1) + f (C.k + 2) * 3 ^ (C.k + 2) = f C.k * 3 ^ C.k + (f (C.k + 1) * 3 ^ (C.k + 1) + f (C.k + 2) * 3 ^ (C.k + 2)) + code C.k f
  omega

theorem checkX_sound (ho : C.Ok) {L : List Nat} {d x y z : Nat} (hc : C.cap d = true) (hk : C.checkX L d x y z = true) (f : Nat → Nat)
    (hf : ∀ i, i < C.m → f i < 3) (hx : f (C.k + 2) = x) (hy : f (C.k + 1) = y) (hz : f C.k = z) : code C.m f ∈ L ∨ ∀ f' : Nat → Nat, (∀ i, i < C.m → f' i < 3) → C.Ineq d f f' := by
  have h0 := all3C_sound _ C.k _ _ _ _ hk f fun i hi => hf i (by show i < C.k + 3; omega)
  have e0 : look C.k (sub3 0 x y z (C.leaf d 0 1 2)) (part f 0) = look C.m (C.leaf d 0 1 2) (part f 0) := look_sub3 (α := Nat) (k := C.k) (C.leaf d 0 1 2) f hx hy hz
  have e1 : look C.k (sub3 1 x y z (C.leaf d 1 0 2)) (part f 1) = look C.m (C.leaf d 1 0 2) (part f 1) := look_sub3 (α := Nat) (k := C.k) (C.leaf d 1 0 2) f hx hy hz
  have e2 : look C.k (sub3 2 x y z (C.leaf d 2 0 1)) (part f 2) = look C.m (C.leaf d 2 0 1) (part f 2) := look_sub3 (α := Nat) (k := C.k) (C.leaf d 2 0 1) f hx hy hz
  have h1 : (okN C.top (Nat.add (look C.k (sub3 0 x y z (C.leaf d 0 1 2)) (part f 0)) (Nat.add (look C.k (sub3 1 x y z (C.leaf d 1 0 2)) (part f 1)) (Nat.add (look C.k (sub3 2 x y z (C.leaf d 2 0 1)) (part f 2)) (C.stat d))))
    || L.any fun j => Nat.beq j (C.top3 x y z + code C.k f)) = true := h0
  rw [e0, e1, e2, Bool.or_eq_true] at h1
  rcases h1 with h1 | h1
  · exact .inr fun f' hf' => ineq_of_row ho hc f f' hf hf' h1
  · left; rw [code_top3, hx, hy, hz]; exact any_beq h1

theorem closed_sound {L : List Nat} (h : C.closed L = true) {f : Nat → Nat} (hf : ∀ i, i < C.m → f i < 3) :
    (code C.m (fun i => swA (f i)) ∈ L → code C.m f ∈ L) ∧ (code C.m (fun i => swB (f i)) ∈ L → code C.m f ∈ L) := by
  unfold closed at h
  rw [List.all_eq_true] at h
  constructor
  · intro hm
    have h1 := h _ hm
    rw [Bool.and_eq_true] at h1
    have h2 := any_beq h1.1
    have e : code C.m (fun i => swA (uncode (code C.m fun i => swA (f i)) i)) = code C.m f := code_congr fun i hi => by
      rw [uncode_code (f := fun i => swA (f i)) (fun i hi => swA_lt (hf i hi)) i hi]; exact swA_swA (hf i hi)
    rw [e] at h2; exact h2
  · intro hm
    have h1 := h _ hm
    rw [Bool.and_eq_true] at h1
    have h2 := any_beq h1.2
    have e : code C.m (fun i => swB (uncode (code C.m fun i => swB (f i)) i)) = code C.m f := code_congr fun i hi => by
      rw [uncode_code (f := fun i => swB (f i)) (fun i hi => swB_lt (hf i hi)) i hi]; exact swB_swB (hf i hi)
    rw [e] at h2; exact h2

/-- the inequality for all page functions that are not in the list -/
theorem ineqX_all (ho : C.Ok) {L : List Nat} {d : Nat} (hc : C.cap d = true) (hL : C.closed L = true) (hk : C.ChecksX L d) :
    ∀ f : Nat → Nat, (∀ i, i < C.m → f i < 3) → code C.m f ∈ L ∨ ∀ f' : Nat → Nat, (∀ i, i < C.m → f' i < 3) → C.Ineq d f f' := by
  obtain ⟨k0, k1, k2, k3, k4⟩ := hk
  refine five_patterns C.k (fun f => code C.m f ∈ L ∨ ∀ f' : Nat → Nat, (∀ i, i < C.m → f' i < 3) → C.Ineq d f f') (fun f hf h => ?_) (fun f hf h => ?_) (fun x y z hm f hf hx hy hz => ?_)
  · rcases h with h | h
    · exact .inl ((closed_sound hL hf).1 h)
    · exact .inr fun f' hf' => ineq_swA hf hf' (h _ fun i hi => swA_lt (hf' i hi))
  · rcases h with h | h
    · exact .inl ((closed_sound hL hf).2 h)
    · exact .inr fun f' hf' => ineq_swB hf hf' (h _ fun i hi => swB_lt (hf' i hi))
  · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact checkX_sound ho hc k0 f hf hx hy hz
    · exact checkX_sound ho hc k1 f hf hx hy hz
    · exact checkX_sound ho hc k2 f hf hx hy hz
    · exact checkX_sound ho hc k3 f hf hx hy hz
    · exact checkX_sound ho hc k4 f hf hx hy hz
end CC
end BookCrossing.Cyclic
