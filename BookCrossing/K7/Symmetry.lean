import BookCrossing.Check.Types
/-! Symmetries of the types for `m = 7`: rotations and reflections of the a-vertices, permutations of the pages. -/
namespace BookCrossing.K7
open BookCrossing BookCrossing.Check
open BookCrossing.Num (K sumN cnt sumN_congr sumN_comm)

/-- a map of types that keeps the numbers of crossings -/
def Inv (σ : Ty 7 → Ty 7) : Prop := ∀ x y, Ty.co (σ x) (σ y) = Ty.co x y
theorem Inv.comp {σ ρ : Ty 7 → Ty 7} (h1 : Inv σ) (h2 : Inv ρ) : Inv fun x => σ (ρ x) := fun x y => (h1 _ _).trans (h2 x y)
theorem Inv.id : Inv fun x => x := fun _ _ => rfl

/-- `gm` acts on the gaps and `ix` on the a-vertices, compatible with the crossing predicate -/
def Geo (gm ix : Nat → Nat) : Prop :=
  (∀ h, h < 7 → ∀ g, g < h → (gm g < gm h ∧ ∀ i, i < 7 → ∀ j, j < 7 → K (gm g) (gm h) i j = K g h (ix i) (ix j)) ∨
    (gm h < gm g ∧ ∀ i, i < 7 → ∀ j, j < 7 → K (gm h) (gm g) j i = K g h (ix i) (ix j))) ∧
  ∀ g, g < 7 → (∀ i, i < 7 → ∀ j, j < 7 → K (gm g) (gm g) i j = K g g (ix i) (ix j)) ∨ (∀ i, i < 7 → ∀ j, j < 7 → K (gm g) (gm g) j i = K g g (ix i) (ix j))

theorem cnt_reindex {ix : Nat → Nat} (hs : ∀ G : Nat → Nat, sumN 7 (fun i => G (ix i)) = sumN 7 G) {g h g' h' : Nat} {f f' f1 f1' : Nat → Nat}
    (hK : ∀ i, i < 7 → ∀ j, j < 7 → K g' h' i j = K g h (ix i) (ix j)) (e : ∀ i, i < 7 → f1 i = f (ix i)) (e' : ∀ i, i < 7 → f1' i = f' (ix i)) :
    cnt 7 g' h' f1 f1' = cnt 7 g h f f' := by
  have h1 : cnt 7 g' h' f1 f1' = sumN 7 fun i => (fun i' => sumN 7 fun j => (fun j' => bif (f i' == f' j') && K g h i' j' then 1 else 0) (ix j)) (ix i) := by
    apply sumN_congr; intro i hi
    apply sumN_congr; intro j hj
    show (bif (f1 i == f1' j) && K g' h' i j then 1 else 0) = _
    rw [hK i hi j hj, e i hi, e' j hj]
  rw [h1, hs fun i' => sumN 7 fun j => (fun j' => bif (f i' == f' j') && K g h i' j' then 1 else 0) (ix j)]
  apply sumN_congr; intro i _
  exact hs fun j' => bif (f i == f' j') && K g h i j' then 1 else 0
theorem cnt_reindex' {ix : Nat → Nat} (hs : ∀ G : Nat → Nat, sumN 7 (fun i => G (ix i)) = sumN 7 G) {g h g' h' : Nat} {f f' f1 f1' : Nat → Nat}
    (hK : ∀ i, i < 7 → ∀ j, j < 7 → K g' h' j i = K g h (ix i) (ix j)) (e : ∀ i, i < 7 → f1 i = f (ix i)) (e' : ∀ i, i < 7 → f1' i = f' (ix i)) :
    cnt 7 g' h' f1' f1 = cnt 7 g h f f' := by
  have h1 : cnt 7 g' h' f1' f1 = sumN 7 fun i => (fun i' => sumN 7 fun j => (fun j' => bif (f i' == f' j') && K g h i' j' then 1 else 0) (ix j)) (ix i) := by
    simp only [cnt]
    rw [sumN_comm]
    apply sumN_congr; intro i hi
    apply sumN_congr; intro j hj
    show (bif (f1' j == f1 i) && K g' h' j i then 1 else 0) = _
    rw [hK i hi j hj, e i hi, e' j hj, show (f' (ix j) == f (ix i)) = (f (ix i) == f' (ix j)) from BEq.comm]
  rw [h1, hs fun i' => sumN 7 fun j => (fun j' => bif (f i' == f' j') && K g h i' j' then 1 else 0) (ix j)]
  apply sumN_congr; intro i _
  exact hs fun j' => bif (f i == f' j') && K g h i j' then 1 else 0

theorem inv_of_geo {gm ix : Nat → Nat} (hG : Geo gm ix) (hs : ∀ G : Nat → Nat, sumN 7 (fun i => G (ix i)) = sumN 7 G) {σ : Ty 7 → Ty 7}
    (h1 : ∀ x, (σ x).g.val = gm x.g.val) (h2 : ∀ x i, i < 7 → (σ x).fn i = x.fn (ix i)) : Inv σ := by
  have lt : ∀ x y : Ty 7, x.g.val < y.g.val → Ty.co (σ x) (σ y) = Ty.co x y := by
    intro x y h
    unfold Ty.co
    rw [ite_eq_left h, h1, h1]
    rcases hG.1 y.g.val y.g.isLt x.g.val h with ⟨a, b⟩ | ⟨a, b⟩
    · rw [ite_eq_left a]; exact cnt_reindex hs b (h2 x) (h2 y)
    · rw [ite_eq_right (Nat.not_lt_of_lt a), ite_eq_left a]; exact cnt_reindex' hs b (h2 x) (h2 y)
  intro x y
  rcases Nat.lt_trichotomy x.g.val y.g.val with h | h | h
  · exact lt x y h
  · unfold Ty.co
    have n0 : ¬ y.g.val < y.g.val := Nat.lt_irrefl _
    have n1 : ¬ gm y.g.val < gm y.g.val := Nat.lt_irrefl _
    rw [h1, h1, h, ite_eq_right n0, ite_eq_right n0, ite_eq_right n1, ite_eq_right n1]
    rcases hG.2 y.g.val y.g.isLt with a | a
    · rw [cnt_reindex hs a (h2 x) (h2 y), cnt_reindex hs a (h2 y) (h2 x)]
    · rw [cnt_reindex' hs a (h2 x) (h2 y), cnt_reindex' hs a (h2 y) (h2 x), Nat.min_comm]
  · rw [Ty.co_symm, lt y x h, Ty.co_symm]

/-- move the last a-vertex to the front -/
def rot (x : Ty 7) : Ty 7 := ⟨x.g + 1, fun i => x.f (i + 6)⟩
/-- reverse the order -/
def mir (x : Ty 7) : Ty 7 := ⟨0 - x.g, fun i => x.f (6 - i)⟩
/-- permute the pages -/
def perm (π : Fin 3 → Fin 3) (x : Ty 7) : Ty 7 := ⟨x.g, fun i => π (x.f i)⟩

theorem rot_inv : Inv rot := by
  refine inv_of_geo (gm := fun g => (g + 1) % 7) (ix := fun i => (i + 6) % 7) (by unfold Geo; decide +kernel) (fun G => ?_) (fun x => rfl) (fun x i hi => ?_)
  · show 0 + G 6 + G 0 + G 1 + G 2 + G 3 + G 4 + G 5 = 0 + G 0 + G 1 + G 2 + G 3 + G 4 + G 5 + G 6; omega
  · match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => rfl
theorem mir_inv : Inv mir := by
  refine inv_of_geo (gm := fun g => (7 - g) % 7) (ix := fun i => 6 - i) (by unfold Geo; decide +kernel) (fun G => ?_) (fun x => ?_) (fun x i hi => ?_)
  · show 0 + G 6 + G 5 + G 4 + G 3 + G 2 + G 1 + G 0 = 0 + G 0 + G 1 + G 2 + G 3 + G 4 + G 5 + G 6; omega
  · show (0 - x.g).val = (7 - x.g.val) % 7
    generalize x.g = g; revert g; decide
  · match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => rfl
theorem perm_inv (π : Fin 3 → Fin 3) (hπ : ∀ a b, π a = π b → a = b) : Inv (perm π) := by
  have key : ∀ (x y : Ty 7) g h, cnt 7 g h (perm π x).fn (perm π y).fn = cnt 7 g h x.fn y.fn := by
    intro x y g h
    apply sumN_congr; intro i hi
    apply sumN_congr; intro j hj
    have e : ((perm π x).fn i == (perm π y).fn j) = (x.fn i == y.fn j) := by
      simp only [Ty.fn, dite_eq_left hi, dite_eq_left hj, perm]
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
      constructor
      · intro e; exact congrArg Fin.val (hπ _ _ (Fin.ext e))
      · intro e; rw [Fin.ext e]
    rw [e]
  intro x y
  unfold Ty.co
  rw [key, key, key, key]; rfl

/-- a power of a map -/
def pow (σ : Ty 7 → Ty 7) : Nat → Ty 7 → Ty 7
  | 0, x => x
  | k + 1, x => σ (pow σ k x)
theorem Inv.pow {σ : Ty 7 → Ty 7} (h : Inv σ) : ∀ k, Inv (pow σ k)
  | 0 => Inv.id
  | k + 1 => h.comp (h.pow k)

/-- the type 2|2001112 -/
def τ : Ty 7 := ⟨2, fun i => match i with | 0 => 2 | 1 => 0 | 2 => 0 | 3 => 1 | 4 => 1 | 5 => 1 | 6 => 2⟩
def isτ (x : Ty 7) : Bool := x.g == 2 && (x.f 0 == 2 && (x.f 1 == 0 && (x.f 2 == 0 && (x.f 3 == 1 && (x.f 4 == 1 && (x.f 5 == 1 && x.f 6 == 2))))))
theorem isτ_eq {x : Ty 7} (h : isτ x = true) : x = τ := by
  simp only [isτ, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  obtain ⟨g, f⟩ := x
  have : f = τ.f := by
    funext i
    match i with
    | 0 => exact h1
    | 1 => exact h2
    | 2 => exact h3
    | 3 => exact h4
    | 4 => exact h5
    | 5 => exact h6
    | 6 => exact h7
  show (⟨g, f⟩ : Ty 7) = ⟨τ.g, τ.f⟩
  rw [this, show g = τ.g from h0]

/-- the six permutations of the pages -/
def perms : List (Fin 3 → Fin 3) := [fun i => i, fun i => i + 1, fun i => i + 2, fun i => 0 - i, fun i => 1 - i, fun i => 2 - i]
theorem perms_inj : ∀ π, π ∈ perms → ∀ a b, π a = π b → a = b := by
  intro π h
  simp only [perms, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h <;> subst h <;> decide

/-- some symmetry maps `x` to the type 2|2001112 -/
def hit (x : Ty 7) : Bool := [0, 1, 2, 3, 4, 5, 6].any fun r => perms.any fun π => isτ (pow rot r (perm π x)) || isτ (pow rot r (mir (perm π x)))
theorem hit_sound {x : Ty 7} (h : hit x = true) : ∃ σ, Inv σ ∧ σ x = τ := by
  simp only [hit, List.any_eq_true, Bool.or_eq_true] at h
  obtain ⟨r, _, π, hπ, h | h⟩ := h
  · exact ⟨fun x => pow rot r (perm π x), (rot_inv.pow r).comp (perm_inv π (perms_inj π hπ)), isτ_eq h⟩
  · exact ⟨fun x => pow rot r (mir (perm π x)), (rot_inv.pow r).comp (mir_inv.comp (perm_inv π (perms_inj π hπ))), isτ_eq h⟩

/-- all types, by their values -/
def mk (g : Fin 7) (a b c d e f h : Fin 3) : Ty 7 := ⟨g, fun i => match i with | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f | 6 => h⟩
theorem eq_mk (x : Ty 7) : x = mk x.g (x.f 0) (x.f 1) (x.f 2) (x.f 3) (x.f 4) (x.f 5) (x.f 6) := by
  obtain ⟨g, f⟩ := x
  show (⟨g, f⟩ : Ty 7) = ⟨g, _⟩
  congr 1
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
end BookCrossing.K7
