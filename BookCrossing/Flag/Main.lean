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

/-- pairs of edges on the same page at the vertices of the first part -/
def sa : Int := SA (fun i p => (D.page i p).val) (List.finRange m) (List.finRange n)
/-- pairs of edges on the same page at the vertices of the second part -/
def sb : Int := SB (fun i p => (D.page i p).val) (List.finRange m) (List.finRange n)
theorem lsum_tie {k : Nat} (α : Fin k → Nat) (inj : ∀ i j, α i = α j → i = j) (F : Fin k → Int) (i : Fin k) : lsum (fun j => F j * tie (α i) (α j)) (List.finRange k) = F i := by
  have h : ∀ j, F j * tie (α i) (α j) = if i = j then F i else 0 := by
    intro j
    by_cases e : i = j
    · rw [ite_eq_left e, e, tie_eq rfl, Int.mul_one]
    · rw [ite_eq_right e, tie_ne fun h => e (inj _ _ h), Int.mul_zero]
  rw [lsum_ext h, lsum_fin]
theorem sum_sa : lsum (fun i => lsum (fun j => lsum (fun p => lsum (fun q => sm ((D.page i p).val = (D.page j q).val) * tie (D.a i) (D.a j)) (List.finRange n)) (List.finRange n)) (List.finRange m)) (List.finRange m) = sa D := by
  unfold sa SA
  refine lsum_ext (fun i => ?_) _
  have h : ∀ j, lsum (fun p => lsum (fun q => sm ((D.page i p).val = (D.page j q).val) * tie (D.a i) (D.a j)) (List.finRange n)) (List.finRange n) =
      lsum (fun p => lsum (fun q => sm ((D.page i p).val = (D.page j q).val)) (List.finRange n)) (List.finRange n) * tie (D.a i) (D.a j) := by
    intro j
    rw [lsum_ext fun p => lsum_smul_right (tie (D.a i) (D.a j)) (fun q => sm ((D.page i p).val = (D.page j q).val)) (List.finRange n), lsum_smul_right]
  rw [lsum_ext h, lsum_tie D.a D.a_inj fun j => lsum (fun p => lsum (fun q => sm ((D.page i p).val = (D.page j q).val)) (List.finRange n)) (List.finRange n)]
  exact lsum_ext (fun p => lsum_ext (fun q => (t0_same _ _).symm) _) _
theorem sum_sb : lsum (fun i => lsum (fun j => lsum (fun p => lsum (fun q => sm ((D.page i p).val = (D.page j q).val) * tie (D.b p) (D.b q)) (List.finRange n)) (List.finRange n)) (List.finRange m)) (List.finRange m) = sb D := by
  unfold sb SB
  refine lsum_ext (fun i => lsum_ext (fun j => lsum_ext (fun p => ?_) _) _) _
  rw [lsum_tie D.b D.b_inj fun q => sm ((D.page i p).val = (D.page j q).val)]
  exact (t0_same _ _).symm
/-- every edge is on the same page as itself -/
theorem sum_same : lsum (fun i => lsum (fun j => lsum (fun p => lsum (fun q => sm ((D.page i p).val = (D.page j q).val) * (tie (D.a i) (D.a j) * tie (D.b p) (D.b q))) (List.finRange n)) (List.finRange n)) (List.finRange m)) (List.finRange m) = m * n := by
  have h1 : ∀ i j p, lsum (fun q => sm ((D.page i p).val = (D.page j q).val) * (tie (D.a i) (D.a j) * tie (D.b p) (D.b q))) (List.finRange n) = sm ((D.page i p).val = (D.page j p).val) * tie (D.a i) (D.a j) := by
    intro i j p
    rw [lsum_ext fun q => (Int.mul_assoc (sm ((D.page i p).val = (D.page j q).val)) (tie (D.a i) (D.a j)) (tie (D.b p) (D.b q))).symm]
    exact lsum_tie D.b D.b_inj (fun q => sm ((D.page i p).val = (D.page j q).val) * tie (D.a i) (D.a j)) p
  have h2 : ∀ i, lsum (fun j => lsum (fun p => sm ((D.page i p).val = (D.page j p).val) * tie (D.a i) (D.a j)) (List.finRange n)) (List.finRange m) = n := by
    intro i
    rw [lsum_ext fun j => lsum_smul_right (tie (D.a i) (D.a j)) (fun p => sm ((D.page i p).val = (D.page j p).val)) (List.finRange n)]
    rw [lsum_tie D.a D.a_inj fun j => lsum (fun p => sm ((D.page i p).val = (D.page j p).val)) (List.finRange n)]
    have h3 : ∀ p : Fin n, sm ((D.page i p).val = (D.page i p).val) = 1 := fun p => ite_eq_left rfl
    rw [lsum_ext h3, lsum_const, List.length_finRange]; simp
  rw [lsum_ext fun i => (lsum_ext (fun j => lsum_ext (h1 i j) _) _).trans (h2 i), lsum_const, List.length_finRange, Int.mul_comm]
theorem sa_copies : SA (bc D L) (prodL (List.finRange m) (List.finRange L)) (prodL (List.finRange n) (List.finRange L)) = L * (L * (L * sa D)) := by
  have e1 : ∀ (i : Fin m) (p : Fin n), lsum (fun Q : Fin n × Fin L => t0 0 2 1 3 (D.page i p).val (D.page i Q.1).val) (prodL (List.finRange n) (List.finRange L)) =
      L * lsum (fun q => t0 0 2 1 3 (D.page i p).val (D.page i q).val) (List.finRange n) := by
    intro i p; rw [lsum_fst (fun q => t0 0 2 1 3 (D.page i p).val (D.page i q).val), List.length_finRange]
  show lsum (fun P : Fin m × Fin L => lsum (fun Q : Fin n × Fin L => lsum (fun Q' : Fin n × Fin L => t0 0 2 1 3 (D.page P.1 Q.1).val (D.page P.1 Q'.1).val) (prodL (List.finRange n) (List.finRange L))) (prodL (List.finRange n) (List.finRange L))) (prodL (List.finRange m) (List.finRange L)) = _
  have e2 : ∀ i : Fin m, lsum (fun Q : Fin n × Fin L => lsum (fun Q' : Fin n × Fin L => t0 0 2 1 3 (D.page i Q.1).val (D.page i Q'.1).val) (prodL (List.finRange n) (List.finRange L))) (prodL (List.finRange n) (List.finRange L)) =
      L * (L * lsum (fun p => lsum (fun q => t0 0 2 1 3 (D.page i p).val (D.page i q).val) (List.finRange n)) (List.finRange n)) := by
    intro i
    rw [lsum_ext fun Q : Fin n × Fin L => e1 i Q.1, lsum_fst (fun p => (L : Int) * lsum (fun q => t0 0 2 1 3 (D.page i p).val (D.page i q).val) (List.finRange n)), List.length_finRange, lsum_smul]
  rw [lsum_ext fun P : Fin m × Fin L => e2 P.1, lsum_fst (fun i => (L : Int) * (L * lsum (fun p => lsum (fun q => t0 0 2 1 3 (D.page i p).val (D.page i q).val) (List.finRange n)) (List.finRange n))), List.length_finRange, lsum_smul, lsum_smul]
  rfl
theorem sb_copies : SB (bc D L) (prodL (List.finRange m) (List.finRange L)) (prodL (List.finRange n) (List.finRange L)) = L * (L * (L * sb D)) := by
  have e1 : ∀ i j : Fin m, lsum (fun Q : Fin n × Fin L => t0 0 2 1 3 (D.page i Q.1).val (D.page j Q.1).val) (prodL (List.finRange n) (List.finRange L)) =
      L * lsum (fun q => t0 0 2 1 3 (D.page i q).val (D.page j q).val) (List.finRange n) := by
    intro i j; rw [lsum_fst (fun q => t0 0 2 1 3 (D.page i q).val (D.page j q).val), List.length_finRange]
  show lsum (fun P : Fin m × Fin L => lsum (fun P' : Fin m × Fin L => lsum (fun Q : Fin n × Fin L => t0 0 2 1 3 (D.page P.1 Q.1).val (D.page P'.1 Q.1).val) (prodL (List.finRange n) (List.finRange L))) (prodL (List.finRange m) (List.finRange L))) (prodL (List.finRange m) (List.finRange L)) = _
  have e2 : ∀ i : Fin m, lsum (fun P' : Fin m × Fin L => lsum (fun Q : Fin n × Fin L => t0 0 2 1 3 (D.page i Q.1).val (D.page P'.1 Q.1).val) (prodL (List.finRange n) (List.finRange L))) (prodL (List.finRange m) (List.finRange L)) =
      L * (L * lsum (fun j => lsum (fun q => t0 0 2 1 3 (D.page i q).val (D.page j q).val) (List.finRange n)) (List.finRange m)) := by
    intro i
    rw [lsum_ext fun P' : Fin m × Fin L => e1 i P'.1, lsum_fst (fun j => (L : Int) * lsum (fun q => t0 0 2 1 3 (D.page i q).val (D.page j q).val) (List.finRange n)), List.length_finRange, lsum_smul]
  rw [lsum_ext fun P : Fin m × Fin L => e2 P.1, lsum_fst (fun i => (L : Int) * (L * lsum (fun j => lsum (fun q => t0 0 2 1 3 (D.page i q).val (D.page j q).val) (List.finRange n)) (List.finRange m))), List.length_finRange, lsum_smul, lsum_smul]
  rfl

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
    (L : Int) * L * (L * L) * (4 * (crossings D : Int) + (sa D + sb D - m * n)) := by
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
      Wo fun P P' Q Q' => 4 * kr D P.1 P'.1 Q.1 Q'.1 + 2 * (sm ((D.page P.1 Q.1).val = (D.page P'.1 Q'.1).val) * tie (D.a P.1) (D.a P'.1) + sm ((D.page P.1 Q.1).val = (D.page P'.1 Q'.1).val) * tie (D.b Q.1) (D.b Q'.1)
        - sm ((D.page P.1 Q.1).val = (D.page P'.1 Q'.1).val) * (tie (D.a P.1) (D.a P'.1) * tie (D.b Q.1) (D.b Q'.1))) :=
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
  rw [h5, h7 fun i j p q => 4 * kr D i j p q + 2 * (sm ((D.page i p).val = (D.page j q).val) * tie (D.a i) (D.a j) + sm ((D.page i p).val = (D.page j q).val) * tie (D.b p) (D.b q)
    - sm ((D.page i p).val = (D.page j q).val) * (tie (D.a i) (D.a j) * tie (D.b p) (D.b q)))] at h6
  have h8 : lsum (fun i => lsum (fun j => lsum (fun p => lsum (fun q => 4 * kr D i j p q + 2 * (sm ((D.page i p).val = (D.page j q).val) * tie (D.a i) (D.a j) + sm ((D.page i p).val = (D.page j q).val) * tie (D.b p) (D.b q)
      - sm ((D.page i p).val = (D.page j q).val) * (tie (D.a i) (D.a j) * tie (D.b p) (D.b q))))
      (List.finRange n)) (List.finRange n)) (List.finRange m)) (List.finRange m) = 2 * (4 * (crossings D : Int) + (sa D + sb D - m * n)) := by
    have a1 := sum_sa D
    have a2 := sum_sb D
    have a3 := sum_same D
    have e : ∀ u v w x : Int, 4 * x + 2 * (u + v - w) = 4 * x + 2 * u + 2 * v + (-2) * w := fun u v w x => by omega
    simp only [e, lsum_add, lsum_smul, two_crossings, a1, a2, a3]
    omega
  rw [h8] at h6
  show 2 * KS (bx D L) (bw D L) (bc D L) I J ≤ _
  rw [h1]
  generalize (Wo fun P P' Q Q' => frD D L P.1 P.2 P'.1 P'.2 Q.1 Q.2 Q'.1 Q'.2) = w at *
  have h9 : (L : Int) * L * (L * L) * (2 * (4 * (crossings D : Int) + (sa D + sb D - m * n))) = 2 * ((L : Int) * L * (L * L) * (4 * (crossings D : Int) + (sa D + sb D - m * n))) := by
    rw [Int.mul_left_comm]
  rw [h9] at h6
  omega

/-- the inequality for `L` copies of every vertex, divided by the common factor -/
theorem copies (hm : 0 < m) (hn : 0 < n) (hL : 0 < L) :
    (L : Int) * (2 * cB * (m * m * (n * n)) + 2 * (cP * (m * sa D) + cQ * (n * sb D)) - cA * (4 * (crossings D : Int) + (sa D + sb D - m * n))) ≤ 12000000000000 * (m * (n * n) + m * m * n) := by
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
  rw [e1, e2, e3, e4, sa_copies, sb_copies] at h1
  have hm' : (0 : Int) < m := by omega
  have hn' : (0 : Int) < n := by omega
  have hL' : (0 : Int) < L := by omega
  have hA : (0 : Int) ≤ cA := Int.natCast_nonneg _
  generalize KS (bx D L) (bw D L) (bc D L) (prodL (List.finRange m) (List.finRange L)) (prodL (List.finRange n) (List.finRange L)) = k at *
  generalize (crossings D : Int) = w at *
  generalize sa D = u at *
  generalize sb D = v at *
  generalize (cA : Int) = A at *
  generalize (cB : Int) = B at *
  generalize (cP : Int) = P at *
  generalize (cQ : Int) = Q at *
  generalize (m : Int) = a at *
  generalize (n : Int) = b at *
  generalize (L : Int) = l at *
  have hl2 : 0 < l * l := Int.mul_pos hL' hL'
  have hp : 0 < a * (b * b) * (l * l * (l * l) * (l * l)) := Int.mul_pos (Int.mul_pos hm' (Int.mul_pos hn' hn')) (Int.mul_pos (Int.mul_pos hl2 hl2) hl2)
  have hal : 0 ≤ a * l := Int.mul_nonneg (by omega) (by omega)
  have hbl : 0 ≤ b * l := Int.mul_nonneg (by omega) (by omega)
  have hab : 0 ≤ a * a * b := Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
  have hab' : 0 ≤ a * (b * b) := Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega))
  have h3 : A * (a * l * (b * l * (b * l))) * (2 * k) ≤ A * (a * l * (b * l * (b * l))) * (l * l * (l * l) * (4 * w + (u + v - a * b))) :=
    Int.mul_le_mul_of_nonneg_left h2 (Int.mul_nonneg hA (Int.mul_nonneg hal (Int.mul_nonneg hbl hbl)))
  have key : l * (2 * B * (a * a * (b * b)) + 2 * (P * (a * u) + Q * (b * v)) - A * (4 * w + (u + v - a * b))) ≤ 6000000000000 * (a * (b * b)) + 12000000000000 * (a * a * b) := by
    apply Int.le_of_mul_le_mul_left _ hp
    have i1 : a * (b * b) * (l * l * (l * l) * (l * l)) * (l * (2 * B * (a * a * (b * b)) + 2 * (P * (a * u) + Q * (b * v)) - A * (4 * w + (u + v - a * b)))) =
        2 * (B * (a * l * (a * l) * (a * l) * (b * l * (b * l) * (b * l) * (b * l)))) +
          2 * (P * (a * l * (a * l) * (b * l * (b * l)) * (l * (l * (l * u)))) + Q * (a * l * (b * l * (b * l) * (b * l)) * (l * (l * (l * v))))) -
          A * (a * l * (b * l * (b * l))) * (l * l * (l * l) * (4 * w + (u + v - a * b))) := by grind
    have i2 : a * (b * b) * (l * l * (l * l) * (l * l)) * (6000000000000 * (a * (b * b)) + 12000000000000 * (a * a * b)) =
        2 * (1000000000000 * (3 * (a * l * (a * l)) * (b * l * (b * l) * (b * l) * (b * l)) + 6 * (b * l * (b * l) * (b * l)) * (a * l * (a * l) * (a * l)))) := by grind
    have i3 : A * (a * l * (b * l * (b * l))) * (2 * k) = 2 * (A * (a * l * (b * l * (b * l)) * k)) := by grind
    rw [i1, i2]
    rw [i3] at h3
    omega
  omega
end

/-- The lower bound with the exact numbers of pairs of edges on the same page at the vertices. -/
theorem lower_bound_exact {m n : Nat} (D : BookDrawing m n 3) :
    2 * (cB : Int) * (m * m * (n * n)) + 2 * (cP * (m * sa D) + cQ * (n * sb D)) ≤ cA * (4 * (crossings D : Int) + (sa D + sb D - m * n)) := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    have h1 : sa D = 0 := rfl
    have h2 : sb D = 0 := rfl
    rw [h1, h2]
    have : 0 ≤ (cA : Int) * (4 * (crossings D : Int) + (0 + 0)) := Int.mul_nonneg (Int.natCast_nonneg _) (by omega)
    simpa using this
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have h1 : sa D = 0 := by
      show lsum (fun _ => (0 : Int)) (List.finRange m) = 0
      rw [lsum_const]; simp
    have h2 : sb D = 0 := by
      show lsum (fun _ => lsum (fun _ => (0 : Int)) (List.finRange m)) (List.finRange m) = 0
      rw [lsum_const]; simp [lsum_const]
    rw [h1, h2]
    have : 0 ≤ (cA : Int) * (4 * (crossings D : Int) + (0 + 0)) := Int.mul_nonneg (Int.natCast_nonneg _) (by omega)
    simpa using this
  let Y : Nat := 12000000000000 * (m * (n * n) + m * m * n)
  have h := copies D (Y + 1) hm hn (Nat.succ_pos _)
  have eY : (Y : Int) = 12000000000000 * (m * (n * n) + m * m * n) := by
    show ((12000000000000 * (m * (n * n) + m * m * n) : Nat) : Int) = _
    simp only [Int.natCast_add, Int.natCast_mul]; rfl
  rw [← eY] at h
  generalize 2 * (cB : Int) * (m * m * (n * n)) + 2 * (cP * (m * sa D) + cQ * (n * sb D)) = p at *
  generalize (cA : Int) * (4 * (crossings D : Int) + (sa D + sb D - m * n)) = q at *
  apply Int.le_of_not_gt
  intro hgt
  have h2 := Int.mul_le_mul_of_nonneg_left (show 1 ≤ p - q by omega) (Int.natCast_nonneg (Y + 1))
  rw [Int.mul_one] at h2
  have := Int.le_trans h2 h
  omega

/-! ## Pairs of edges on the same page -/
/-- `1` if `u = p` -/
def is (p u : Nat) : Int := if u = p then 1 else 0
theorem is_sum {u : Nat} (h : u < 3) : is 0 u + is 1 u + is 2 u = 1 := by
  match u, h with | 0, _ | 1, _ | 2, _ => decide
theorem same_is {u v : Nat} (h : u < 3) : t0 0 2 1 3 u v = is 0 u * is 0 v + is 1 u * is 1 v + is 2 u * is 2 v := by
  rw [t0_same]
  unfold sm
  match u, h with
  | 0, _ | 1, _ | 2, _ => simp only [is]; by_cases h0 : v = 0 <;> by_cases h1 : v = 1 <;> by_cases h2 : v = 2 <;> simp_all <;> omega
theorem lsum_prod2 {α : Type} (f : α → Int) (J : List α) : lsum (fun a => lsum (fun b => f a * f b) J) J = lsum f J * lsum f J := by
  rw [lsum_ext fun a => lsum_smul (f a) f J, lsum_smul_right]
theorem lsum_len {α : Type} (g : α → Nat) (hg : ∀ a, g a < 3) (J : List α) : lsum (fun a => is 0 (g a)) J + lsum (fun a => is 1 (g a)) J + lsum (fun a => is 2 (g a)) J = J.length := by
  rw [← lsum_add, ← lsum_add, lsum_ext fun a => is_sum (hg a), lsum_const]; omega
theorem lsum_is {α : Type} (g : α → Nat) (hg : ∀ a, g a < 3) (J : List α) : lsum (fun a => lsum (fun b => t0 0 2 1 3 (g a) (g b)) J) J =
    lsum (fun a => is 0 (g a)) J * lsum (fun a => is 0 (g a)) J + lsum (fun a => is 1 (g a)) J * lsum (fun a => is 1 (g a)) J + lsum (fun a => is 2 (g a)) J * lsum (fun a => is 2 (g a)) J := by
  rw [lsum_ext fun a => lsum_ext (fun b => same_is (hg a)) J]
  simp only [lsum_add]
  rw [lsum_prod2, lsum_prod2, lsum_prod2]
theorem mul_self (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
theorem is_nonneg (p u : Nat) : 0 ≤ is p u := by unfold is; split <;> omega
/-- The number of pairs of edges on the same page at one vertex is at least a third of all pairs, and at most the number of all pairs. -/
theorem same_bound {α : Type} (g : α → Nat) (hg : ∀ a, g a < 3) (J : List α) :
    (J.length : Int) * J.length ≤ 3 * lsum (fun a => lsum (fun b => t0 0 2 1 3 (g a) (g b)) J) J ∧ lsum (fun a => lsum (fun b => t0 0 2 1 3 (g a) (g b)) J) J ≤ (J.length : Int) * J.length := by
  rw [lsum_is g hg, ← lsum_len g hg J]
  have h0 : 0 ≤ lsum (fun a => is 0 (g a)) J := lsum_nonneg (fun a => is_nonneg 0 (g a)) J
  have h1 : 0 ≤ lsum (fun a => is 1 (g a)) J := lsum_nonneg (fun a => is_nonneg 1 (g a)) J
  have h2 : 0 ≤ lsum (fun a => is 2 (g a)) J := lsum_nonneg (fun a => is_nonneg 2 (g a)) J
  generalize lsum (fun a => is 0 (g a)) J = x at *
  generalize lsum (fun a => is 1 (g a)) J = y at *
  generalize lsum (fun a => is 2 (g a)) J = z at *
  constructor
  · have k1 := mul_self (x - y)
    have k2 := mul_self (y - z)
    have k3 := mul_self (x - z)
    have e : 3 * (x * x + y * y + z * z) = (x + y + z) * (x + y + z) + ((x - y) * (x - y) + (y - z) * (y - z) + (x - z) * (x - z)) := by grind
    omega
  · have k1 := Int.mul_nonneg h0 h1
    have k2 := Int.mul_nonneg h1 h2
    have k3 := Int.mul_nonneg h0 h2
    have e : (x + y + z) * (x + y + z) = x * x + y * y + z * z + 2 * (x * y + y * z + x * z) := by grind
    omega
section
variable {m n : Nat} (D : BookDrawing m n 3)
theorem sa_bound : (m : Int) * (n * n) ≤ 3 * sa D ∧ sa D ≤ m * (n * n) := by
  have h := fun i => same_bound (fun p => (D.page i p).val) (fun p => (D.page i p).isLt) (List.finRange n)
  have h1 := lsum_mono (L := List.finRange m) fun i _ => (h i).1
  have h2 := lsum_mono (L := List.finRange m) fun i _ => (h i).2
  simp only [lsum_smul, lsum_const, List.length_finRange] at h1 h2
  have e : (m : Int) * (n * n) = n * (n * m) := by grind
  rw [e]
  exact ⟨h1, h2⟩
theorem sb_bound : (m : Int) * m * n ≤ 3 * sb D ∧ sb D ≤ m * m * n := by
  have e : sb D = lsum (fun p => lsum (fun i => lsum (fun j => t0 0 2 1 3 (D.page i p).val (D.page j p).val) (List.finRange m)) (List.finRange m)) (List.finRange n) := by
    show lsum (fun i => lsum (fun j => lsum (fun p => t0 0 2 1 3 (D.page i p).val (D.page j p).val) (List.finRange n)) (List.finRange m)) (List.finRange m) = _
    rw [lsum_ext fun i => lsum_comm (fun j p => t0 0 2 1 3 (D.page i p).val (D.page j p).val) (List.finRange n) (List.finRange m),
      lsum_comm (fun i p => lsum (fun j => t0 0 2 1 3 (D.page i p).val (D.page j p).val) (List.finRange m)) (List.finRange n) (List.finRange m)]
  have h := fun p => same_bound (fun i => (D.page i p).val) (fun i => (D.page i p).isLt) (List.finRange m)
  have h1 := lsum_mono (L := List.finRange n) fun p _ => (h p).1
  have h2 := lsum_mono (L := List.finRange n) fun p _ => (h p).2
  simp only [lsum_smul, lsum_const, List.length_finRange] at h1 h2
  rw [e, Int.mul_assoc]
  exact ⟨h1, h2⟩
/-- The lower bound for all `m` and `n`. -/
theorem lower_bound_all : (6 * (cB : Int) + 2 * cP + 2 * cQ) * (m * m * (n * n)) + 3 * (cA * (m * n)) ≤ cA * (12 * (crossings D : Int) + 3 * (m * n * (m + n))) := by
  have h := lower_bound_exact D
  obtain ⟨a1, a2⟩ := sa_bound D
  obtain ⟨b1, b2⟩ := sb_bound D
  have hA : (0 : Int) ≤ cA := Int.natCast_nonneg _
  have hP : (0 : Int) ≤ cP := Int.natCast_nonneg _
  have hQ : (0 : Int) ≤ cQ := Int.natCast_nonneg _
  have hm : (0 : Int) ≤ m := Int.natCast_nonneg _
  have hn : (0 : Int) ≤ n := Int.natCast_nonneg _
  have k1 := Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_left a1 hm) hP
  have k2 := Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_left b1 hn) hQ
  have k3 := Int.mul_le_mul_of_nonneg_left (Int.add_le_add a2 b2) hA
  generalize sa D = u at *
  generalize sb D = v at *
  generalize (crossings D : Int) = w at *
  generalize (cA : Int) = A at *
  generalize (cB : Int) = B at *
  generalize (cP : Int) = P at *
  generalize (cQ : Int) = Q at *
  generalize (m : Int) = a at *
  generalize (n : Int) = b at *
  have e1 : (6 * B + 2 * P + 2 * Q) * (a * a * (b * b)) = 3 * (2 * B * (a * a * (b * b))) + 2 * (P * (a * (a * (b * b)))) + 2 * (Q * (b * (a * a * b))) := by grind
  have e2 : A * (12 * w + 3 * (a * b * (a + b))) = 3 * (A * (4 * w)) + 3 * (A * (a * (b * b) + a * a * b)) := by grind
  have e3 : P * (a * (3 * u)) = 3 * (P * (a * u)) := by grind
  have e4 : Q * (b * (3 * v)) = 3 * (Q * (b * v)) := by grind
  have e5 : A * (4 * w + (u + v - a * b)) = A * (4 * w) + A * (u + v) - A * (a * b) := by grind
  rw [e3] at k1
  rw [e4] at k2
  rw [e5] at h
  rw [e1, e2]
  omega
/-- A better error term if `m` and `n` are not too small. -/
theorem lower_bound_large (h1 : cA ≤ 2 * cP * m) (h2 : cA ≤ 2 * cQ * n) :
    (6 * (cB : Int) + 2 * cP + 2 * cQ) * (m * m * (n * n)) + 3 * (cA * (m * n)) ≤ cA * (12 * (crossings D : Int) + m * n * (m + n)) := by
  have h := lower_bound_exact D
  have a1 := (sa_bound D).1
  have b1 := (sb_bound D).1
  have g1 : (0 : Int) ≤ 2 * cP * m - cA := by
    have : (cA : Int) ≤ 2 * cP * m := by exact_mod_cast h1
    omega
  have g2 : (0 : Int) ≤ 2 * cQ * n - cA := by
    have : (cA : Int) ≤ 2 * cQ * n := by exact_mod_cast h2
    omega
  have k1 := Int.mul_nonneg g1 (Int.sub_nonneg_of_le a1)
  have k2 := Int.mul_nonneg g2 (Int.sub_nonneg_of_le b1)
  generalize sa D = u at *
  generalize sb D = v at *
  generalize (crossings D : Int) = w at *
  generalize (cA : Int) = A at *
  generalize (cB : Int) = B at *
  generalize (cP : Int) = P at *
  generalize (cQ : Int) = Q at *
  generalize (m : Int) = a at *
  generalize (n : Int) = b at *
  have e1 : (2 * P * a - A) * (3 * u - a * (b * b)) = 6 * (P * (a * u)) - 2 * (P * (a * a * (b * b))) - 3 * (A * u) + A * (a * (b * b)) := by grind
  have e2 : (2 * Q * b - A) * (3 * v - a * a * b) = 6 * (Q * (b * v)) - 2 * (Q * (a * a * (b * b))) - 3 * (A * v) + A * (a * a * b) := by grind
  have e3 : (6 * B + 2 * P + 2 * Q) * (a * a * (b * b)) = 3 * (2 * B * (a * a * (b * b))) + 2 * (P * (a * a * (b * b))) + 2 * (Q * (a * a * (b * b))) := by grind
  have e4 : A * (12 * w + a * b * (a + b)) = 3 * (A * (4 * w)) + A * (a * (b * b)) + A * (a * a * b) := by grind
  have e5 : A * (4 * w + (u + v - a * b)) = A * (4 * w) + A * u + A * v - A * (a * b) := by grind
  rw [e1] at k1
  rw [e2] at k2
  rw [e5] at h
  rw [e3, e4]
  omega
/-- `0.0275 m² n² - m n (m + n) / 4 + m n / 4 ≤ c` for all `m` and `n` -/
theorem lower_bound : 11 * (m * m * (n * n)) + 100 * (m * n) ≤ 400 * crossings D + 100 * (m * n * (m + n)) := by
  have h := lower_bound_all D
  have e1 : (6 * (cB : Int) + 2 * cP + 2 * cQ) = 33000000 := by decide
  have e2 : (cA : Int) = 100000000 := by decide
  have hX : (m : Int) * m * (n * n) = ((m * m * (n * n) : Nat) : Int) := by simp only [Int.natCast_mul]
  have hY : (m : Int) * n * (m + n) = ((m * n * (m + n) : Nat) : Int) := by simp only [Int.natCast_mul, Int.natCast_add]
  have hZ : (m : Int) * n = ((m * n : Nat) : Int) := (Int.natCast_mul m n).symm
  rw [e1, e2, hX, hY, hZ] at h
  generalize m * m * (n * n) = u at *
  generalize m * n * (m + n) = w at *
  generalize m * n = z at *
  omega
/-- `0.0275 m² n² - m n (m + n) / 12 + m n / 4 ≤ c` for `m, n ≥ 100` -/
theorem lower_bound_100 (hm : 100 ≤ m) (hn : 100 ≤ n) : 33 * (m * m * (n * n)) + 300 * (m * n) ≤ 1200 * crossings D + 100 * (m * n * (m + n)) := by
  have p1 : cA ≤ 2 * cP * 100 := by decide
  have p2 : cA ≤ 2 * cQ * 100 := by decide
  have h := lower_bound_large D (Nat.le_trans p1 (Nat.mul_le_mul_left _ hm)) (Nat.le_trans p2 (Nat.mul_le_mul_left _ hn))
  have e1 : (6 * (cB : Int) + 2 * cP + 2 * cQ) = 33000000 := by decide
  have e2 : (cA : Int) = 100000000 := by decide
  have hX : (m : Int) * m * (n * n) = ((m * m * (n * n) : Nat) : Int) := by simp only [Int.natCast_mul]
  have hY : (m : Int) * n * (m + n) = ((m * n * (m + n) : Nat) : Int) := by simp only [Int.natCast_mul, Int.natCast_add]
  have hZ : (m : Int) * n = ((m * n : Nat) : Int) := (Int.natCast_mul m n).symm
  rw [e1, e2, hX, hY, hZ] at h
  generalize m * m * (n * n) = u at *
  generalize m * n * (m + n) = w at *
  generalize m * n = z at *
  omega
end
end BookCrossing.Flag
