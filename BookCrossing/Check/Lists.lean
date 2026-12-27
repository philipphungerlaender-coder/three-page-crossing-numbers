import BookCrossing.Check.Minimal
import BookCrossing.Check.Drawing
/-! Lists with the least sum over all pairs of elements, lists with multiplicities, and the number of the elements of a list with a property. -/
namespace BookCrossing
variable {ι : Type}

section
variable (F : ι → ι → Int)
/-- no list of the same length has a smaller sum over all pairs -/
def IsMinP (T : List ι) : Prop := ∀ T' : List ι, T'.length = T.length → pairs F T ≤ pairs F T'

theorem pairs_nonneg (h : ∀ a b, 0 ≤ F a b) : ∀ L : List ι, 0 ≤ pairs F L
  | [] => Int.le_refl _
  | a :: L => Int.add_nonneg (lsum_nonneg (h a) L) (pairs_nonneg h L)

theorem exists_isMinP (h : ∀ a b, 0 ≤ F a b) (T : List ι) : ∃ T' : List ι, T'.length = T.length ∧ IsMinP F T' := by
  have key : ∀ N : Nat, ∀ T : List ι, (pairs F T).toNat ≤ N → ∃ T' : List ι, T'.length = T.length ∧ IsMinP F T' := by
    intro N
    induction N with
    | zero =>
      intro T hT
      refine ⟨T, rfl, fun T' _ => ?_⟩
      have := pairs_nonneg F h T'; omega
    | succ N ih =>
      intro T hT
      by_cases c : IsMinP F T
      · exact ⟨T, rfl, c⟩
      · have : ∃ T' : List ι, T'.length = T.length ∧ pairs F T' < pairs F T := Classical.byContradiction fun hn =>
          c fun T' hl => Int.not_lt.mp fun hlt => hn ⟨T', hl, hlt⟩
        obtain ⟨T', hl, hlt⟩ := this
        have h0 := pairs_nonneg F h T'
        obtain ⟨T'', h1, h2⟩ := ih T' (by omega)
        exact ⟨T'', h1.trans hl, h2⟩
  exact key _ T (Nat.le_refl _)

/-- the row sums of the elements of a minimal list are nearly equal -/
theorem IsMinP.row (sym : ∀ a b, F a b = F b a) {T : List ι} (nn : ∀ a b, 0 ≤ F a b) (s : Int) (hs : ∀ a, F a a ≤ s) (hT : IsMinP F T) {a : ι} (ha : a ∈ T) (b : ι) :
    lsum (F a) T ≤ lsum (F b) T + s := by
  obtain ⟨L1, L2, rfl⟩ := List.append_of_mem ha
  have h1 := hT (L1 ++ b :: L2) (by simp)
  have h2 := dsum_replace F sym a b L1 L2
  have h3 := dsum_eq_pairs F sym (L1 ++ a :: L2)
  have h4 := dsum_eq_pairs F sym (L1 ++ b :: L2)
  have d : lsum (fun x => F x x) (L1 ++ b :: L2) - F b b = lsum (fun x => F x x) (L1 ++ a :: L2) - F a a := by
    rw [lsum_append, lsum_append]; simp only [lsum]; omega
  have := nn a b; have := hs a
  omega
end

/-! ### Lists with multiplicities -/
/-- every element `t` of the list repeated `m t` times -/
def blow (m : ι → Nat) (T : List ι) : List ι := T.flatMap fun t => List.replicate (m t) t
theorem lsum_repl (G : ι → Int) (x : ι) : ∀ w : Nat, lsum G (List.replicate w x) = w * G x
  | 0 => by simp [lsum]
  | w + 1 => by simp only [List.replicate_succ, lsum, lsum_repl G x w, Int.natCast_add]; grind
theorem lsum_blow (m : ι → Nat) (G : ι → Int) : ∀ T : List ι, lsum G (blow m T) = lsum (fun t => (m t : Int) * G t) T
  | [] => rfl
  | t :: T => by
    show lsum G (List.replicate (m t) t ++ blow m T) = _
    rw [lsum_append, lsum_repl, lsum_blow m G T]; rfl
theorem dsum_blow (m : ι → Nat) (F : ι → ι → Int) (T : List ι) : dsum F (blow m T) = dsum (fun x y => (m x : Int) * ((m y : Int) * F x y)) T := by
  unfold dsum
  rw [lsum_blow]
  apply lsum_ext; intro x
  rw [lsum_blow, ← lsum_smul]

/-! ### Counting -/
theorem mul_abs_le {u v x y : Int} (h1 : -x ≤ u) (h2 : u ≤ x) (h3 : -y ≤ v) (h4 : v ≤ y) : -(x * y) ≤ u * v ∧ u * v ≤ x * y := by
  have p := Int.mul_nonneg (a := x - u) (b := y + v) (by omega) (by omega)
  have q := Int.mul_nonneg (a := x + u) (b := y - v) (by omega) (by omega)
  have p' := Int.mul_nonneg (a := x - u) (b := y - v) (by omega) (by omega)
  have q' := Int.mul_nonneg (a := x + u) (b := y + v) (by omega) (by omega)
  have e1 : (x - u) * (y + v) + (x + u) * (y - v) = 2 * (x * y) - 2 * (u * v) := by grind
  have e2 : (x - u) * (y - v) + (x + u) * (y + v) = 2 * (x * y) + 2 * (u * v) := by grind
  omega
theorem lsum_abs_le {g : ι → Int} {B : Int} {T : List ι} (h : ∀ a, a ∈ T → -B ≤ g a ∧ g a ≤ B) : -(T.length * B) ≤ lsum g T ∧ lsum g T ≤ T.length * B := by
  have h1 := lsum_mono (L := T) (F := fun _ => -B) (G := g) fun a ha => (h a ha).1
  have h2 := lsum_mono (L := T) (F := g) (G := fun _ => B) fun a ha => (h a ha).2
  rw [lsum_const] at h1 h2
  have e1 : -B * (T.length : Int) = -(T.length * B) := by grind
  have e2 : B * (T.length : Int) = T.length * B := by grind
  rw [e1] at h1; rw [e2] at h2; exact ⟨h1, h2⟩
namespace Lists
theorem le_lsum_mem {F : ι → Int} (hF : ∀ a, 0 ≤ F a) : ∀ {L : List ι} {x : ι}, x ∈ L → F x ≤ lsum F L
  | [], _, hx => by simp at hx
  | a :: L, x, hx => by
    have h1 := hF a
    have h2 := lsum_nonneg hF L
    simp only [lsum]
    rcases List.mem_cons.mp hx with e | e
    · subst e; omega
    · have := le_lsum_mem hF e; omega
theorem dsum_append (F : ι → ι → Int) (sym : ∀ a b, F a b = F b a) (L L' : List ι) : dsum F (L ++ L') = dsum F L + 2 * lsum (fun x => lsum (F x) L') L + dsum F L' := by
  have e : lsum (fun x => lsum (F x) L) L' = lsum (fun x => lsum (F x) L') L := by
    rw [lsum_comm F L L']; apply lsum_ext; intro x; apply lsum_ext; intro y; exact sym y x
  unfold dsum
  rw [lsum_append, lsum_ext (fun x => lsum_append (F x) L L') L, lsum_ext (fun x => lsum_append (F x) L L') L', lsum_add, lsum_add, e]; omega

open Classical in
/-- 1 or 0 -/
noncomputable def ind (p : Prop) : Int := if p then 1 else 0
theorem ind_pos {p : Prop} (hp : p) : ind p = 1 := ite_eq_left hp
theorem ind_neg {p : Prop} (hp : ¬ p) : ind p = 0 := ite_eq_right hp
theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by
  by_cases c : p
  · rw [ind_pos c]; decide
  · rw [ind_neg c]; decide
/-- number of elements that are equal to `x` -/
noncomputable def cnt (x : ι) (T : List ι) : Int := lsum (fun y => ind (y = x)) T
/-- number of elements with a property -/
noncomputable def num (p : ι → Prop) (T : List ι) : Int := lsum (fun y => ind (p y)) T
theorem cnt_nonneg (x : ι) (T : List ι) : 0 ≤ cnt x T := lsum_nonneg (fun y => ind_nonneg (y = x)) T
theorem num_add (p : ι → Prop) (T : List ι) : num p T + num (fun x => ¬ p x) T = T.length := by
  unfold num
  rw [← lsum_add, lsum_ext (G := fun _ => (1 : Int)) fun x => ?_, lsum_const, Int.one_mul]
  show ind (p x) + ind (¬ p x) = 1
  by_cases c : p x
  · rw [ind_pos c, ind_neg (fun h => h c)]; rfl
  · rw [ind_neg c, ind_pos c]; rfl
/-- If `E` contains all elements, then `d num p ≤ |E| b`, as soon as `d cnt x ≤ b` for all `x` with the property. -/
theorem num_le {E : List ι} (hE : ∀ x, x ∈ E) (p : ι → Prop) (T : List ι) (d b : Int) (hd : 0 ≤ d) (hb : 0 ≤ b) (H : ∀ x, p x → d * cnt x T ≤ b) : d * num p T ≤ b * E.length := by
  have h1 : num p T ≤ lsum (fun x => lsum (fun y => ind (p x) * ind (y = x)) T) E := by
    rw [lsum_comm]
    apply lsum_mono; intro y _
    have := le_lsum_mem (F := fun x => ind (p x) * ind (y = x)) (fun x => Int.mul_nonneg (ind_nonneg _) (ind_nonneg _)) (hE y)
    have e : ind (p y) * ind (y = y) = ind (p y) := by rw [ind_pos (rfl : y = y), Int.mul_one]
    rw [e] at this; exact this
  have h2 : lsum (fun x => d * lsum (fun y => ind (p x) * ind (y = x)) T) E ≤ lsum (fun _ => b) E := by
    apply lsum_mono; intro x _
    rw [lsum_smul]
    by_cases c : p x
    · rw [ind_pos c, Int.one_mul]; exact H x c
    · rw [ind_neg c, Int.zero_mul, Int.mul_zero]; exact hb
  rw [lsum_smul, lsum_const] at h2
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_left h1 hd) h2
end Lists
end BookCrossing
