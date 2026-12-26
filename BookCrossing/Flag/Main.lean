import BookCrossing.Flag.BlowUp
import BookCrossing.Check.Drawing
/-! # A lower bound for all `m` and `n`

Every 3-page drawing of `K_{m,n}` has at least `0.0275 m² n² - m n (m + n) / 4` crossings. -/
namespace BookCrossing.Flag
open BookCrossing BookCrossing.Num

theorem lsum_fst {α β : Type} (u : α → Int) (A : List α) (B : List β) : lsum (fun P : α × β => u P.1) (prodL A B) = B.length * lsum u A := by
  rw [lsum_prod]
  simp only [lsum_const]
  rw [lsum_smul_right, Int.mul_comm]

section
variable {m n : Nat} (D : BookDrawing m n 3) (L : Nat)
/-- positions and pages of the copies -/
def bx (P : Fin m × Fin L) : Nat := D.a P.1 * L + P.2.val
def bw (Q : Fin n × Fin L) : Nat := D.b Q.1 * L + Q.2.val
def bc (P : Fin m × Fin L) (Q : Fin n × Fin L) : Nat := (D.page P.1 Q.1).val

/-- the crossing of the edges `i p` and `j q` -/
def kr (i j : Fin m) (p q : Fin n) : Int := ch ((D.page i p).val = (D.page j q).val) (D.a i) (D.b p) (D.a j) (D.b q)
def frD (i : Fin m) (s : Fin L) (j : Fin m) (s' : Fin L) (p : Fin n) (t : Fin L) (q : Fin n) (t' : Fin L) : Int :=
  ch ((D.page i p).val = (D.page j q).val) (D.a i * L + s.val) (D.b p * L + t.val) (D.a j * L + s'.val) (D.b q * L + t'.val)

theorem ties_inj {k : Nat} (α : Fin k → Nat) (inj : ∀ i j, α i = α j → i = j) (i : Fin k) : lsum (fun j => tie (α i) (α j)) (List.finRange k) = 1 := by
  have h : ∀ j, tie (α i) (α j) = if i = j then 1 else 0 := by
    intro j
    by_cases e : i = j
    · rw [ite_eq_left e, e]; exact tie_eq rfl
    · rw [ite_eq_right e]; exact tie_ne fun h => e (inj _ _ h)
  rw [lsum_ext h, lsum_fin]
theorem ties_copies {k : Nat} (α : Fin k → Nat) (inj : ∀ i j, α i = α j → i = j) :
    ties (fun P : Fin k × Fin L => α P.1 * L + P.2.val) (prodL (List.finRange k) (List.finRange L)) = k * L := by
  have key : ∀ (i : Fin k) (s : Fin L), lsum (fun Q : Fin k × Fin L => tie (α i * L + s.val) (α Q.1 * L + Q.2.val)) (prodL (List.finRange k) (List.finRange L)) = 1 := by
    intro i s
    rw [lsum_prod]
    have h : ∀ j, lsum (fun s' : Fin L => tie (α i * L + s.val) (α j * L + s'.val)) (List.finRange L) = if i = j then 1 else 0 := by
      intro j
      by_cases e : i = j
      · subst e
        rw [ite_eq_left rfl]
        have h1 : ∀ s' : Fin L, tie (α i * L + s.val) (α i * L + s'.val) = if s = s' then 1 else 0 := by
          intro s'
          by_cases f : s = s'
          · rw [ite_eq_left f, f]; exact tie_eq rfl
          · rw [ite_eq_right f]; exact tie_ne fun h => f (Fin.ext (by omega))
        rw [lsum_ext h1, lsum_fin]
      · rw [ite_eq_right e]
        have h1 : ∀ s' : Fin L, tie (α i * L + s.val) (α j * L + s'.val) = 0 := by
          intro s'
          apply tie_ne
          have hne : α i ≠ α j := fun h => e (inj _ _ h)
          have p1 := copy_iff hne s.isLt s'.isLt
          have p2 := copy_iff hne.symm s'.isLt s.isLt
          omega
        rw [lsum_ext h1, lsum_const]; simp
    rw [lsum_ext h, lsum_fin]
  show lsum (fun P : Fin k × Fin L => lsum (fun Q : Fin k × Fin L => tie (α P.1 * L + P.2.val) (α Q.1 * L + Q.2.val)) (prodL (List.finRange k) (List.finRange L))) (prodL (List.finRange k) (List.finRange L)) = _
  rw [lsum_ext fun P : Fin k × Fin L => key P.1 P.2, lsum_const, length_prod, List.length_finRange, List.length_finRange]
  simp

/-- twice the number of crossings -/
theorem two_crossings : lsum (fun i => lsum (fun j => lsum (fun p => lsum (fun q => kr D i j p q) (List.finRange n)) (List.finRange n)) (List.finRange m)) (List.finRange m) = 2 * (crossings D : Int) := by
  have h1 : ∀ p q, (cr D p q : Int) = lsum (fun i => lsum (fun j => kr D i j p q) (List.finRange m)) (List.finRange m) := by
    intro p q
    simp only [cr, sumFin, sum_eq_lsum]
    refine lsum_ext (fun i => lsum_ext (fun j => ?_) _) _
    unfold kr ch
    by_cases h : D.page i p = D.page j q ∧ Alternate (D.a i) (D.b p) (D.a j) (D.b q)
    · rw [ite_eq_left h, ite_eq_left ⟨congrArg Fin.val h.1, h.2⟩]; rfl
    · rw [ite_eq_right h, ite_eq_right fun h2 => h ⟨Fin.ext h2.1, h2.2⟩]; rfl
  have h2 : dsum (fun p q => (cr D p q : Int)) (List.finRange n) = 2 * (crossings D : Int) := by
    rw [dsum_eq_pairs _ (fun p q => by
      by_cases e : p = q
      · rw [e]
      · rw [cr_symm D e]), ← crossings_eq_pairs]
    have h3 : ∀ p, (cr D p p : Int) = 0 := by
      intro p
      rw [h1]
      have : ∀ i j, kr D i j p p = 0 := by
        intro i j
        unfold kr ch
        exact ite_eq_right fun h => by have := h.2; unfold Alternate at this; omega
      rw [lsum_ext fun i => (lsum_ext (this i) _).trans (lsum_const 0 _), lsum_const]; simp
    rw [lsum_ext h3, lsum_const]; simp
  rw [← h2]
  unfold dsum
  rw [lsum_ext fun i => lsum_comm (fun j p => lsum (fun q => kr D i j p q) (List.finRange n)) (List.finRange n) (List.finRange m),
    lsum_comm (fun i p => lsum (fun j => lsum (fun q => kr D i j p q) (List.finRange n)) (List.finRange m)) (List.finRange n) (List.finRange m)]
  refine lsum_ext (fun p => ?_) _
  rw [lsum_ext fun i => lsum_comm (fun j q => kr D i j p q) (List.finRange n) (List.finRange m),
    lsum_comm (fun i q => lsum (fun j => kr D i j p q) (List.finRange m)) (List.finRange n) (List.finRange m)]
  exact lsum_ext (fun q => (h1 p q).symm) _

/-- the crossings between the copies -/
theorem KS_le : 2 * KS (bx D L) (bw D L) (bc D L) (prodL (List.finRange m) (List.finRange L)) (prodL (List.finRange n) (List.finRange L)) ≤
    (L : Int) * L * (L * L) * (4 * (crossings D : Int) + (m * (n * n) + m * m * n)) := by
  let I := prodL (List.finRange m) (List.finRange L)
  let J := prodL (List.finRange n) (List.finRange L)
  let Wo : ((Fin m × Fin L) → (Fin m × Fin L) → (Fin n × Fin L) → (Fin n × Fin L) → Int) → Int := fun F => lsum (fun P => lsum (fun P' => lsum (fun Q => lsum (fun Q' => F P P' Q Q') J) J) I) I
  have hadd : ∀ F K, Wo (fun P P' Q Q' => F P P' Q Q' + K P P' Q Q') = Wo F + Wo K := by
    intro F K
    simp only [Wo, lsum_add]
  have h1 : KS (bx D L) (bw D L) (bc D L) I J = Wo fun P P' Q Q' => frD D L P.1 P.2 P'.1 P'.2 Q.1 Q.2 Q'.1 Q'.2 := rfl
  have sI : ∀ F : Fin m → Fin L → Fin m → Fin L → (Fin n × Fin L) → (Fin n × Fin L) → Int, Wo (fun P P' Q Q' => F P.1 P'.2 P'.1 P.2 Q Q') = Wo fun P P' Q Q' => F P.1 P.2 P'.1 P'.2 Q Q' := by
    intro F
    exact swap_snd (fun i s j s' => lsum (fun Q => lsum (fun Q' => F i s j s' Q Q') J) J) (List.finRange m) (List.finRange L)
  have sJ : ∀ F : (Fin m × Fin L) → (Fin m × Fin L) → Fin n → Fin L → Fin n → Fin L → Int, Wo (fun P P' Q Q' => F P P' Q.1 Q'.2 Q'.1 Q.2) = Wo fun P P' Q Q' => F P P' Q.1 Q.2 Q'.1 Q'.2 := by
    intro F
    exact lsum_ext (fun P => lsum_ext (fun P' => swap_snd (F P P') (List.finRange n) (List.finRange L)) _) _
  have h2 := sI fun i s j s' Q Q' => frD D L i s j s' Q.1 Q.2 Q'.1 Q'.2
  have h3 := sJ fun P P' p t q t' => frD D L P.1 P.2 P'.1 P'.2 p t q t'
  have h4 := (sJ fun P P' p t q t' => frD D L P.1 P'.2 P'.1 P.2 p t q t').trans h2
  have h5 : Wo (fun P P' Q Q' => frD D L P.1 P.2 P'.1 P'.2 Q.1 Q.2 Q'.1 Q'.2 + frD D L P.1 P'.2 P'.1 P.2 Q.1 Q.2 Q'.1 Q'.2 +
      (frD D L P.1 P.2 P'.1 P'.2 Q.1 Q'.2 Q'.1 Q.2 + frD D L P.1 P'.2 P'.1 P.2 Q.1 Q'.2 Q'.1 Q.2)) = 4 * Wo fun P P' Q Q' => frD D L P.1 P.2 P'.1 P'.2 Q.1 Q.2 Q'.1 Q'.2 := by
    rw [hadd (fun P P' Q Q' => _ + _) (fun P P' Q Q' => _ + _), hadd, hadd, h2, h3, h4]; omega
  have h6 : Wo (fun P P' Q Q' => frD D L P.1 P.2 P'.1 P'.2 Q.1 Q.2 Q'.1 Q'.2 + frD D L P.1 P'.2 P'.1 P.2 Q.1 Q.2 Q'.1 Q'.2 +
      (frD D L P.1 P.2 P'.1 P'.2 Q.1 Q'.2 Q'.1 Q.2 + frD D L P.1 P'.2 P'.1 P.2 Q.1 Q'.2 Q'.1 Q.2)) ≤
      Wo fun P P' Q Q' => 4 * kr D P.1 P'.1 Q.1 Q'.1 + 2 * (tie (D.a P.1) (D.a P'.1) + tie (D.b Q.1) (D.b Q'.1)) :=
    lsum_mono fun P _ => lsum_mono fun P' _ => lsum_mono fun Q _ => lsum_mono fun Q' _ =>
      four_copies ((D.page P.1 Q.1).val = (D.page P'.1 Q'.1).val) (D.a P.1) (D.a P'.1) (D.b Q.1) (D.b Q'.1) L P.2.val P'.2.val Q.2.val Q'.2.val P.2.isLt P'.2.isLt Q.2.isLt Q'.2.isLt
        (D.ab _ _) (D.ab _ _) (D.ab _ _) (D.ab _ _)
  have h7 : ∀ u : Fin m → Fin m → Fin n → Fin n → Int, Wo (fun P P' Q Q' => u P.1 P'.1 Q.1 Q'.1) =
      (L : Int) * L * (L * L) * lsum (fun i => lsum (fun j => lsum (fun p => lsum (fun q => u i j p q) (List.finRange n)) (List.finRange n)) (List.finRange m)) (List.finRange m) := by
    intro u
    show lsum (fun P : Fin m × Fin L => lsum (fun P' : Fin m × Fin L => lsum (fun Q : Fin n × Fin L => lsum (fun Q' : Fin n × Fin L => u P.1 P'.1 Q.1 Q'.1) J) J) I) I = _
    have e1 : ∀ (i j : Fin m) (Q : Fin n × Fin L), lsum (fun Q' : Fin n × Fin L => u i j Q.1 Q'.1) J = L * lsum (fun q => u i j Q.1 q) (List.finRange n) := by
      intro i j Q; rw [lsum_fst (fun q => u i j Q.1 q), List.length_finRange]
    have e2 : ∀ (i j : Fin m), lsum (fun Q : Fin n × Fin L => lsum (fun Q' : Fin n × Fin L => u i j Q.1 Q'.1) J) J = L * (L * lsum (fun p => lsum (fun q => u i j p q) (List.finRange n)) (List.finRange n)) := by
      intro i j
      rw [lsum_ext (e1 i j), lsum_fst (fun p => (L : Int) * lsum (fun q => u i j p q) (List.finRange n)), List.length_finRange, lsum_smul]
    have e3 : ∀ i : Fin m, lsum (fun P' : Fin m × Fin L => lsum (fun Q : Fin n × Fin L => lsum (fun Q' : Fin n × Fin L => u i P'.1 Q.1 Q'.1) J) J) I =
        L * (L * (L * lsum (fun j => lsum (fun p => lsum (fun q => u i j p q) (List.finRange n)) (List.finRange n)) (List.finRange m))) := by
      intro i
      rw [lsum_ext fun P' : Fin m × Fin L => e2 i P'.1, lsum_fst (fun j => (L : Int) * (L * lsum (fun p => lsum (fun q => u i j p q) (List.finRange n)) (List.finRange n))), List.length_finRange, lsum_smul, lsum_smul]
    rw [lsum_ext fun P : Fin m × Fin L => e3 P.1, lsum_fst (fun i => (L : Int) * (L * (L * lsum (fun j => lsum (fun p => lsum (fun q => u i j p q) (List.finRange n)) (List.finRange n)) (List.finRange m)))),
      List.length_finRange, lsum_smul, lsum_smul, lsum_smul]
    simp only [Int.mul_assoc]
  rw [h5, h7 fun i j p q => 4 * kr D i j p q + 2 * (tie (D.a i) (D.a j) + tie (D.b p) (D.b q))] at h6
  have h8 : lsum (fun i => lsum (fun j => lsum (fun p => lsum (fun q => 4 * kr D i j p q + 2 * (tie (D.a i) (D.a j) + tie (D.b p) (D.b q))) (List.finRange n)) (List.finRange n)) (List.finRange m)) (List.finRange m) =
      2 * (4 * (crossings D : Int) + (m * (n * n) + m * m * n)) := by
    simp only [lsum_add, lsum_smul, lsum_const, ties_inj D.a D.a_inj, ties_inj D.b D.b_inj, lsum_smul_right, two_crossings, List.length_finRange]
    grind
  rw [h8] at h6
  show 2 * KS (bx D L) (bw D L) (bc D L) I J ≤ _
  rw [h1]
  generalize (Wo fun P P' Q Q' => frD D L P.1 P.2 P'.1 P'.2 Q.1 Q.2 Q'.1 Q'.2) = w at *
  have h9 : (L : Int) * L * (L * L) * (2 * (4 * (crossings D : Int) + (m * (n * n) + m * m * n))) = 2 * ((L : Int) * L * (L * L) * (4 * (crossings D : Int) + (m * (n * n) + m * m * n))) := by
    rw [Int.mul_left_comm]
  rw [h9] at h6
  omega

/-- the inequality for `L` copies of every vertex, divided by the common factor -/
theorem copies (hm : 0 < m) (hn : 0 < n) (hL : 0 < L) :
    (L : Int) * (2 * cB * (m * m * (n * n)) - cA * (4 * (crossings D : Int) + (m * (n * n) + m * m * n))) ≤ 12000000000000 * (m * (n * n) + m * m * n) := by
  have h1 := crude (bx D L) (bw D L) (bc D L) (prodL (List.finRange m) (List.finRange L)) (prodL (List.finRange n) (List.finRange L))
    (by
      intro P Q
      have h := D.ab P.1 Q.1
      have p1 := copy_iff h P.2.isLt Q.2.isLt
      have p2 := copy_iff h.symm Q.2.isLt P.2.isLt
      show D.a P.1 * L + P.2.val ≠ D.b Q.1 * L + Q.2.val
      omega)
    (fun P Q => (D.page P.1 Q.1).isLt)
  have h2 := KS_le D L
  have e1 : ties (bx D L) (prodL (List.finRange m) (List.finRange L)) = m * L := ties_copies L D.a D.a_inj
  have e2 : ties (bw D L) (prodL (List.finRange n) (List.finRange L)) = n * L := ties_copies L D.b D.b_inj
  have e3 : (((prodL (List.finRange m) (List.finRange L)).length : Nat) : Int) = m * L := by rw [length_prod, List.length_finRange, List.length_finRange, Int.natCast_mul]
  have e4 : (((prodL (List.finRange n) (List.finRange L)).length : Nat) : Int) = n * L := by rw [length_prod, List.length_finRange, List.length_finRange, Int.natCast_mul]
  rw [e1, e2, e3, e4] at h1
  have hm' : (0 : Int) < m := by omega
  have hn' : (0 : Int) < n := by omega
  have hL' : (0 : Int) < L := by omega
  have hA : (0 : Int) ≤ cA := Int.natCast_nonneg _
  generalize KS (bx D L) (bw D L) (bc D L) (prodL (List.finRange m) (List.finRange L)) (prodL (List.finRange n) (List.finRange L)) = k at *
  generalize (crossings D : Int) = w at *
  generalize (cA : Int) = A at *
  generalize (cB : Int) = B at *
  generalize (m : Int) = a at *
  generalize (n : Int) = b at *
  generalize (L : Int) = l at *
  have hl2 : 0 < l * l := Int.mul_pos hL' hL'
  have hp : 0 < a * (b * b) * (l * l * (l * l) * (l * l)) := Int.mul_pos (Int.mul_pos hm' (Int.mul_pos hn' hn')) (Int.mul_pos (Int.mul_pos hl2 hl2) hl2)
  have hal : 0 ≤ a * l := Int.mul_nonneg (by omega) (by omega)
  have hbl : 0 ≤ b * l := Int.mul_nonneg (by omega) (by omega)
  have hab : 0 ≤ a * a * b := Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
  have hab' : 0 ≤ a * (b * b) := Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega))
  have h3 : A * (a * l * (b * l * (b * l))) * (2 * k) ≤ A * (a * l * (b * l * (b * l))) * (l * l * (l * l) * (4 * w + (a * (b * b) + a * a * b))) :=
    Int.mul_le_mul_of_nonneg_left h2 (Int.mul_nonneg hA (Int.mul_nonneg hal (Int.mul_nonneg hbl hbl)))
  have key : l * (2 * B * (a * a * (b * b)) - A * (4 * w + (a * (b * b) + a * a * b))) ≤ 6000000000000 * (a * (b * b)) + 12000000000000 * (a * a * b) := by
    apply Int.le_of_mul_le_mul_left _ hp
    have i1 : a * (b * b) * (l * l * (l * l) * (l * l)) * (l * (2 * B * (a * a * (b * b)) - A * (4 * w + (a * (b * b) + a * a * b)))) =
        2 * (B * (a * l * (a * l) * (a * l) * (b * l * (b * l) * (b * l) * (b * l)))) - A * (a * l * (b * l * (b * l))) * (l * l * (l * l) * (4 * w + (a * (b * b) + a * a * b))) := by grind
    have i2 : a * (b * b) * (l * l * (l * l) * (l * l)) * (6000000000000 * (a * (b * b)) + 12000000000000 * (a * a * b)) =
        2 * (1000000000000 * (3 * (a * l * (a * l)) * (b * l * (b * l) * (b * l) * (b * l)) + 6 * (b * l * (b * l) * (b * l)) * (a * l * (a * l) * (a * l)))) := by grind
    have i3 : A * (a * l * (b * l * (b * l))) * (2 * k) = 2 * (A * (a * l * (b * l * (b * l)) * k)) := by grind
    rw [i1, i2]
    rw [i3] at h3
    omega
  omega
end

/-- Every 3-page drawing of `K_{m,n}` has at least `B / (2 A) m² n² - m n (m + n) / 4` crossings with `B / (2 A) = 11 / 400 = 0.0275`. -/
theorem lower_bound_exact {m n : Nat} (D : BookDrawing m n 3) : 2 * cB * (m * m * (n * n)) ≤ cA * (4 * crossings D + (m * (n * n) + m * m * n)) := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; simp
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  let Y : Nat := 12000000000000 * (m * (n * n) + m * m * n)
  have h := copies D (Y + 1) hm hn (Nat.succ_pos _)
  have eY : (Y : Int) = 12000000000000 * (m * (n * n) + m * m * n) := by
    show ((12000000000000 * (m * (n * n) + m * m * n) : Nat) : Int) = _
    simp only [Int.natCast_add, Int.natCast_mul]; rfl
  rw [← eY] at h
  have e : ((2 * cB * (m * m * (n * n)) : Nat) : Int) - ((cA * (4 * crossings D + (m * (n * n) + m * m * n)) : Nat) : Int) =
      2 * cB * (m * m * (n * n)) - cA * (4 * (crossings D : Int) + (m * (n * n) + m * m * n)) := by
    simp only [Int.natCast_add, Int.natCast_mul]; rfl
  rw [← e] at h
  apply Int.ofNat_le.1
  apply Int.le_of_not_gt
  intro hgt
  have h1 : 1 ≤ ((2 * cB * (m * m * (n * n)) : Nat) : Int) - ((cA * (4 * crossings D + (m * (n * n) + m * m * n)) : Nat) : Int) := by omega
  have h2 := Int.mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg (Y + 1))
  rw [Int.mul_one] at h2
  have := Int.le_trans h2 h
  omega

/-- Every 3-page drawing of `K_{m,n}` has at least `(11 m² n² - 100 m n (m + n)) / 400` crossings. -/
theorem lower_bound {m n : Nat} (D : BookDrawing m n 3) : 11 * (m * m * (n * n)) ≤ 400 * crossings D + 100 * (m * n * (m + n)) := by
  have h := lower_bound_exact D
  have e : m * (n * n) + m * m * n = m * n * (m + n) := by grind
  have hA : cA = 100000000 := rfl
  have hB : cB = 5500000 := rfl
  rw [e, hA, hB] at h
  generalize m * m * (n * n) = u at *
  generalize m * n * (m + n) = w at *
  omega
end BookCrossing.Flag
