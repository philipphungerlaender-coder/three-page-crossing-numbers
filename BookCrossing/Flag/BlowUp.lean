import BookCrossing.Flag.Crude
/-! Every vertex is replaced by `L` neighbouring copies. The number of crossings grows by the factor `L ^ 4` up to a term of lower order in `m` and `n`. -/
namespace BookCrossing.Flag
open BookCrossing BookCrossing.Num

/-! ## Sums over products of lists -/
def prodL {α β : Type} (A : List α) (B : List β) : List (α × β) := A.flatMap fun a => B.map fun b => (a, b)
theorem lsum_prod {α β : Type} (F : α × β → Int) (B : List β) : ∀ A : List α, lsum F (prodL A B) = lsum (fun a => lsum (fun b => F (a, b)) B) A
  | [] => rfl
  | a :: A => by
    show lsum F (B.map (fun b => (a, b)) ++ prodL A B) = _
    rw [lsum_append, lsum_map, lsum_prod F B A]; rfl
theorem length_prod {α β : Type} (B : List β) : ∀ A : List α, (prodL A B).length = A.length * B.length
  | [] => by simp [prodL]
  | a :: A => by
    show (B.map (fun b => (a, b)) ++ prodL A B).length = _
    rw [List.length_append, List.length_map, length_prod B A, List.length_cons, Nat.succ_mul, Nat.add_comm]
/-- the second components of the two arguments can be exchanged -/
theorem swap_snd {α β : Type} (F : α → β → α → β → Int) (A : List α) (B : List β) :
    lsum (fun P => lsum (fun P' => F P.1 P'.2 P'.1 P.2) (prodL A B)) (prodL A B) = lsum (fun P => lsum (fun P' => F P.1 P.2 P'.1 P'.2) (prodL A B)) (prodL A B) := by
  simp only [lsum_prod]
  refine lsum_ext (fun a => ?_) A
  rw [lsum_comm (fun b a' => lsum (fun b' => F a b' a' b) B) A B, lsum_comm (fun b a' => lsum (fun b' => F a b a' b') B) A B]
  exact lsum_ext (fun a' => lsum_comm (fun b b' => F a b' a' b) B B) A
theorem lsum_single {α : Type} [DecidableEq α] (i : α) (r : Int) : ∀ L : List α, L.Nodup → i ∈ L → lsum (fun j => if i = j then r else 0) L = r
  | a :: L, hn, hi => by
    rw [List.nodup_cons] at hn
    simp only [lsum]
    by_cases h : i = a
    · subst h
      have : lsum (fun j => if i = j then r else 0) L = lsum (fun _ => 0) L := lsum_congr fun j hj => by
        rw [ite_eq_right]; intro e; exact hn.1 (e ▸ hj)
      rw [this, lsum_const]; simp
    · have hi' : i ∈ L := by
        rcases List.mem_cons.1 hi with e | e
        · exact absurd e h
        · exact e
      rw [ite_eq_right h, lsum_single i r L hn.2 hi']; simp
theorem lsum_fin {n : Nat} (i : Fin n) (r : Int) : lsum (fun j => if i = j then r else 0) (List.finRange n) = r :=
  lsum_single i r _ (List.nodup_finRange n) (List.mem_finRange i)

/-! ## Positions of the copies -/
theorem copy_lt {u v L s t : Nat} (h : u < v) (hs : s < L) : u * L + s < v * L + t := by
  have h1 : (u + 1) * L ≤ v * L := Nat.mul_le_mul_right L h
  rw [Nat.succ_mul] at h1; omega
theorem copy_iff {u v L s t : Nat} (h : u ≠ v) (hs : s < L) (ht : t < L) : u * L + s < v * L + t ↔ u < v := by
  constructor
  · intro h1
    rcases Nat.lt_or_ge u v with h2 | h2
    · exact h2
    · have := copy_lt (t := s) (show v < u by omega) ht; omega
  · intro h1; exact copy_lt h1 hs

/-- a crossing pair of chords on the same page, as a number -/
def ch (q : Prop) [Decidable q] (x y u v : Nat) : Int := if q ∧ Alternate x y u v then 1 else 0
theorem ch_bound (q : Prop) [Decidable q] (x y u v : Nat) : 0 ≤ ch q x y u v ∧ ch q x y u v ≤ 1 := by unfold ch; split <;> omega
theorem ch_congr (q : Prop) [Decidable q] {x y u v x' y' u' v' : Nat} (h : Alternate x y u v ↔ Alternate x' y' u' v') : ch q x y u v = ch q x' y' u' v' := by
  unfold ch
  by_cases h1 : q ∧ Alternate x y u v
  · rw [ite_eq_left h1, ite_eq_left ⟨h1.1, h.1 h1.2⟩]
  · rw [ite_eq_right h1, ite_eq_right fun h2 => h1 ⟨h2.1, h.2 h2.2⟩]
theorem ch_two (q : Prop) [Decidable q] {x y u v x' y' u' v' : Nat} (h : ¬ (Alternate x y u v ∧ Alternate x' y' u' v')) : ch q x y u v + ch q x' y' u' v' ≤ 1 := by
  have h1 := ch_bound q x y u v
  have h2 := ch_bound q x' y' u' v'
  by_cases h3 : q ∧ Alternate x y u v
  · have : ch q x' y' u' v' = 0 := by unfold ch; exact ite_eq_right fun h4 => h ⟨h3.2, h4.2⟩
    omega
  · have : ch q x y u v = 0 := by unfold ch; exact ite_eq_right h3
    omega

theorem alternate_iff (x y u v : Nat) : Alternate x y u v ↔ ((x < u ∧ u < y ∨ y < u ∧ u < x) ∧ (v < x ∧ v < y ∨ x < v ∧ y < v)) ∨ ((x < v ∧ v < y ∨ y < v ∧ v < x) ∧ (u < x ∧ u < y ∨ x < u ∧ y < u)) := by
  unfold Alternate; omega

theorem four_copies0 (q : Prop) [Decidable q] (a a' b b' L s s' t t' : Nat) (hs : s < L) (hs' : s' < L) (ht : t < L) (ht' : t' < L)
    (h1 : a ≠ b) (h2 : a ≠ b') (h3 : a' ≠ b) (h4 : a' ≠ b') :
    ch q (a * L + s) (b * L + t) (a' * L + s') (b' * L + t') + ch q (a * L + s') (b * L + t) (a' * L + s) (b' * L + t')
      + (ch q (a * L + s) (b * L + t') (a' * L + s') (b' * L + t) + ch q (a * L + s') (b * L + t') (a' * L + s) (b' * L + t))
      ≤ 4 * ch q a b a' b' + 2 * (tie a a' + tie b b' - tie a a' * tie b b') := by
  have hK := ch_bound q a b a' b'
  have ha := tie_bound a a'
  have hb := tie_bound b b'
  by_cases e : a = a'
  · subst e
    rw [tie_eq rfl]
    by_cases f : b = b'
    · subst f
      rw [tie_eq rfl]
      have key : ∀ t t', t < L → t' < L → ch q (a * L + s) (b * L + t) (a * L + s') (b * L + t') + ch q (a * L + s') (b * L + t) (a * L + s) (b * L + t') ≤ 1 := by
        intro t t' ht ht'
        apply ch_two
        rw [alternate_iff, alternate_iff]
        simp only [copy_iff h1 hs ht, copy_iff h1 hs' ht, copy_iff h1 hs ht', copy_iff h1 hs' ht', copy_iff h1.symm ht hs, copy_iff h1.symm ht hs', copy_iff h1.symm ht' hs, copy_iff h1.symm ht' hs']
        omega
      have k1 := key t t' ht ht'
      have k2 := key t' t ht' ht
      omega
    · have key : ∀ t t', t < L → t' < L → ch q (a * L + s) (b * L + t) (a * L + s') (b' * L + t') + ch q (a * L + s') (b * L + t) (a * L + s) (b' * L + t') ≤ 1 := by
        intro t t' ht ht'
        apply ch_two
        rw [alternate_iff, alternate_iff]
        simp only [copy_iff h1 hs ht, copy_iff h1 hs' ht, copy_iff h2 hs ht', copy_iff h2 hs' ht', copy_iff h1.symm ht hs, copy_iff h1.symm ht hs', copy_iff h2.symm ht' hs, copy_iff h2.symm ht' hs']
        omega
      have k1 := key t t' ht ht'
      have k2 := key t' t ht' ht
      omega
  · by_cases f : b = b'
    · subst f
      rw [tie_eq (rfl : b = b)]
      have key : ∀ s s', s < L → s' < L → ch q (a * L + s) (b * L + t) (a' * L + s') (b * L + t') + ch q (a * L + s) (b * L + t') (a' * L + s') (b * L + t) ≤ 1 := by
        intro s s' hs hs'
        apply ch_two
        rw [alternate_iff, alternate_iff]
        simp only [copy_iff h1 hs ht, copy_iff h1 hs ht', copy_iff h3 hs' ht, copy_iff h3 hs' ht', copy_iff h1.symm ht hs, copy_iff h1.symm ht' hs, copy_iff h3.symm ht hs', copy_iff h3.symm ht' hs']
        omega
      have k1 := key s s' hs hs'
      have k2 := key s' s hs' hs
      omega
    · have key : ∀ s s' t t', s < L → s' < L → t < L → t' < L → ch q (a * L + s) (b * L + t) (a' * L + s') (b' * L + t') = ch q a b a' b' := by
        intro s s' t t' hs hs' ht ht'
        apply ch_congr
        rw [alternate_iff, alternate_iff]
        simp only [copy_iff h2 hs ht', copy_iff h3 hs' ht, copy_iff e hs hs', copy_iff f ht ht', copy_iff h2.symm ht' hs, copy_iff h3.symm ht hs',
          copy_iff (Ne.symm e) hs' hs, copy_iff (Ne.symm f) ht' ht]
      rw [tie_ne e, tie_ne f, key s s' t t' hs hs' ht ht', key s' s t t' hs' hs ht ht', key s s' t' t hs hs' ht' ht, key s' s t' t hs' hs ht' ht]
      omega
/-- `1` if `q` holds, otherwise `0` -/
def sm (q : Prop) [Decidable q] : Int := if q then 1 else 0
/-- The four orders of the copies together: `2` if the original chords have a common end or are equal, otherwise four times the crossing of the original chords; and nothing if the chords are on different pages. -/
theorem four_copies (q : Prop) [Decidable q] (a a' b b' L s s' t t' : Nat) (hs : s < L) (hs' : s' < L) (ht : t < L) (ht' : t' < L)
    (h1 : a ≠ b) (h2 : a ≠ b') (h3 : a' ≠ b) (h4 : a' ≠ b') :
    ch q (a * L + s) (b * L + t) (a' * L + s') (b' * L + t') + ch q (a * L + s') (b * L + t) (a' * L + s) (b' * L + t')
      + (ch q (a * L + s) (b * L + t') (a' * L + s') (b' * L + t) + ch q (a * L + s') (b * L + t') (a' * L + s) (b' * L + t))
      ≤ 4 * ch q a b a' b' + 2 * (sm q * tie a a' + sm q * tie b b' - sm q * (tie a a' * tie b b')) := by
  by_cases hq : q
  · have e : sm q = 1 := ite_eq_left hq
    rw [e, Int.one_mul, Int.one_mul, Int.one_mul]
    exact four_copies0 q a a' b b' L s s' t t' hs hs' ht ht' h1 h2 h3 h4
  · have e : sm q = 0 := ite_eq_right hq
    have z : ∀ x y u v, ch q x y u v = 0 := fun x y u v => ite_eq_right fun h => hq h.1
    rw [e, z, z, z, z, z]; simp
theorem t0_same (c d : Nat) : t0 0 2 1 3 c d = sm (c = d) := by
  unfold sm
  by_cases h : c = d
  · subst h
    rw [ite_eq_left rfl]
    show (bif (cyc 0 1 2 != cyc 0 3 2) && Nat.beq c c then (1 : Int) else 0) = 1
    rw [Nat.beq_refl]; rfl
  · rw [ite_eq_right h]
    have : Nat.beq c d = false := by
      cases hb : Nat.beq c d
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hb) h
    show (bif (cyc 0 1 2 != cyc 0 3 2) && Nat.beq c d then (1 : Int) else 0) = 0
    rw [this, Bool.and_false]; rfl
end BookCrossing.Flag
