import BookCrossing.Cyclic.Triple
/-! Crossings of all types with the three types of a triple, with a value for every type of a short list that is added to the number of crossings. -/
namespace BookCrossing.Cyclic
open BookCrossing BookCrossing.Check
open BookCrossing.Num (W pack ones pack_add pack_const pack_congr okN okN_one Local)

variable {m : Nat}
/-- packed values of a list of indices with values -/
noncomputable def markV (b : Nat) (F : List (Nat × Nat)) : Nat := List.rec (motive := fun _ => Nat) 0 (fun e _ ih => Nat.add ih (Nat.mul e.2 (Nat.pow 2 (Nat.mul b e.1)))) F
/-- all digits of `x` that are not 0 belong to the list -/
noncomputable def okV (b m : Nat) (F : List (Nat × Nat)) (x : Nat) : Bool :=
  allC b (fun c v => or (Nat.beq v 0) (F.any fun e => and (Nat.beq e.1 c) (Nat.beq e.2 v))) m 0 x
/-- the values modulo 4, plus `2 ^ c - s` -/
noncomputable def shiftV (c m s : Nat) (F : List (Nat × Nat)) : Nat :=
  Nat.add (packF (Nat.succ c) m (fun v => Nat.mod v 4) (untab (Nat.succ c) m (markV (Nat.succ c) F))) (Nat.mul (Nat.sub (Nat.pow 2 c) s) (ones (Nat.succ c) m))
/-- the number of crossings with three types plus the value is at least `s` -/
noncomputable def tri3V (c m s : Nat) (F : List (Nat × Nat)) (A B Z : List Nat) (d0 d1 d2 : Nat) : Bool :=
  and (okV (Nat.succ c) m F (markV (Nat.succ c) F)) (A.all fun a => B.all fun b => Z.all fun z =>
    okN (Nat.mul (Nat.pow 2 c) (ones (Nat.succ c) m)) (Nat.add (rowC (Nat.succ c) m d0 (uncode a)) (Nat.add (rowC (Nat.succ c) m d1 (uncode b)) (Nat.add (rowC (Nat.succ c) m d2 (uncode z)) (shiftV c m s F)))))

theorem tri3V_sound {c s : Nat} (hc : 3 * (m * m) + 3 < 2 ^ c) (hs : s ≤ 2 ^ c) {F : List (Nat × Nat)} {A B Z : List Nat} {d0 d1 d2 : Nat} (h : tri3V c m s F A B Z d0 d1 d2 = true)
    {a b z : Nat} (ha : a ∈ A) (hb : b ∈ B) (hz : z ∈ Z) (f' : Nat → Nat) (hf' : ∀ i, i < m → f' i < 3) :
    ∃ v, s ≤ crel m d0 (uncode a) f' + (crel m d1 (uncode b) f' + crel m d2 (uncode z) f') + v ∧ (v = 0 ∨ (code m f', v) ∈ F) := by
  have h' : (okV (c + 1) m F (markV (c + 1) F) && (A.all fun a => B.all fun b => Z.all fun z =>
    okN (Nat.mul (Nat.pow 2 c) (ones (c + 1) m)) (rowC (c + 1) m d0 (uncode a) + (rowC (c + 1) m d1 (uncode b) + (rowC (c + 1) m d2 (uncode z) + shiftV c m s F))))) = true := h
  rw [Bool.and_eq_true] at h'
  obtain ⟨h1, h2⟩ := h'
  have h3 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h2 a ha) b hb) z hz
  have two : 2 ^ (c + 1) = 2 * 2 ^ c := by rw [Nat.pow_succ]; omega
  have hm : m * m < 2 ^ (c + 1) := by omega
  have hu : ∀ a i, i < m → uncode a i < 3 := fun a i _ => uncode_lt a i
  have e4 : shiftV c m s F = pack (c + 1) m fun f => dig (c + 1) m (markV (c + 1) F) f % 4 + (2 ^ c - s) := by
    unfold shiftV
    rw [packF_eq, pack_add, pack_const]; rfl
  rw [rowC_eq hm d0 _ (hu a), rowC_eq hm d1 _ (hu b), rowC_eq hm d2 _ (hu z), e4, ← pack_add, ← pack_add, ← pack_add] at h3
  have hi : ∀ f, dig (c + 1) m (markV (c + 1) F) f % 4 ≤ 3 := fun f => by omega
  have h4 := okN_one (c := c) (d := m) (fun f f2 e => by
      show _ + (_ + (_ + (_ + _))) = _ + (_ + (_ + (_ + _)))
      rw [crel_congr d0 (fun _ _ => rfl) e, crel_congr d1 (fun _ _ => rfl) e, crel_congr d2 (fun _ _ => rfl) e, dig_congr _ _ _ _ _ e]) (fun f => by
      have := crel_le m d0 (uncode a) f
      have := crel_le m d1 (uncode b) f
      have := crel_le m d2 (uncode z) f
      have := hi f
      show _ + (_ + (_ + (_ + _))) < _
      omega) h3 f' hf'
  have h4 : 2 ^ c ≤ crel m d0 (uncode a) f' + (crel m d1 (uncode b) f' + (crel m d2 (uncode z) f' + (dig (c + 1) m (markV (c + 1) F) f' % 4 + (2 ^ c - s)))) := h4
  have h5 := allC_sound (c + 1) _ m 0 _ h1 f' hf'
  rw [Nat.zero_add] at h5
  have h6 : (Nat.beq (dig (c + 1) m (markV (c + 1) F) f') 0 || F.any fun e => Nat.beq e.1 (code m f') && Nat.beq e.2 (dig (c + 1) m (markV (c + 1) F) f')) = true := h5
  refine ⟨dig (c + 1) m (markV (c + 1) F) f', by omega, ?_⟩
  rw [Bool.or_eq_true, List.any_eq_true] at h6
  rcases h6 with h6 | ⟨e, he, h8⟩
  · exact .inl (Nat.eq_of_beq_eq_true h6)
  · rw [Bool.and_eq_true] at h8
    right; rw [← Nat.eq_of_beq_eq_true h8.1, ← Nat.eq_of_beq_eq_true h8.2]; exact he
end BookCrossing.Cyclic
