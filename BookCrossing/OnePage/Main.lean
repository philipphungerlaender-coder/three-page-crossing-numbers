import BookCrossing.OnePage.BlowUp
import BookCrossing.OnePage.Count
/-! # A lower bound for all `m` and `n` and every number of pages

A certificate for `k` pages proves a lower bound for the number of crossings of all `k`-page drawings of `K_{m,n}`. -/
namespace BookCrossing.OnePage
open BookCrossing

theorem lsum_fst {α β : Type} (u : α → Int) (A : List α) (B : List β) : lsum (fun P : α × β => u P.1) (prodL A B) = B.length * lsum u A := by
  rw [lsum_prod]
  simp only [lsum_const]
  rw [lsum_smul_right, Int.mul_comm]

section
variable {m n k : Nat} (D : BookDrawing m n k) (L : Nat)
/-- positions and pages of the copies -/
def bx (P : Fin m × Fin L) : Nat := D.a P.1 * L + P.2.val
def bw (Q : Fin n × Fin L) : Nat := D.b Q.1 * L + Q.2.val
def bc (P : Fin m × Fin L) (Q : Fin n × Fin L) : Nat := (D.page P.1 Q.1).val

/-- the crossing of the edges `i p` and `j q` -/
def kr (i j : Fin m) (p q : Fin n) : Int := ch ((D.page i p).val = (D.page j q).val) (D.a i) (D.b p) (D.a j) (D.b q)
def frD (i : Fin m) (s : Fin L) (j : Fin m) (s' : Fin L) (p : Fin n) (t : Fin L) (q : Fin n) (t' : Fin L) : Int :=
  ch ((D.page i p).val = (D.page j q).val) (D.a i * L + s.val) (D.b p * L + t.val) (D.a j * L + s'.val) (D.b q * L + t'.val)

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
def sa : Int := lsum (fun i => lsum (fun p => lsum (fun q => sm ((D.page i p).val = (D.page i q).val)) (List.finRange n)) (List.finRange n)) (List.finRange m)
/-- pairs of edges on the same page at the vertices of the second part -/
def sb : Int := lsum (fun i => lsum (fun j => lsum (fun p => sm ((D.page i p).val = (D.page j p).val)) (List.finRange n)) (List.finRange m)) (List.finRange m)
theorem lsum_tie {k : Nat} (α : Fin k → Nat) (inj : ∀ i j, α i = α j → i = j) (F : Fin k → Int) (i : Fin k) : lsum (fun j => F j * tie (α i) (α j)) (List.finRange k) = F i := by
  have h : ∀ j, F j * tie (α i) (α j) = if i = j then F i else 0 := by
    intro j
    by_cases e : i = j
    · rw [ite_eq_left e, e, tie_eq rfl, Int.mul_one]
    · rw [ite_eq_right e, tie_ne fun h => e (inj _ _ h), Int.mul_zero]
  rw [lsum_ext h, lsum_fin]
theorem sum_sa : lsum (fun i => lsum (fun j => lsum (fun p => lsum (fun q => sm ((D.page i p).val = (D.page j q).val) * tie (D.a i) (D.a j)) (List.finRange n)) (List.finRange n)) (List.finRange m)) (List.finRange m) = sa D := by
  unfold sa
  refine lsum_ext (fun i => ?_) _
  have h : ∀ j, lsum (fun p => lsum (fun q => sm ((D.page i p).val = (D.page j q).val) * tie (D.a i) (D.a j)) (List.finRange n)) (List.finRange n) =
      lsum (fun p => lsum (fun q => sm ((D.page i p).val = (D.page j q).val)) (List.finRange n)) (List.finRange n) * tie (D.a i) (D.a j) := by
    intro j
    rw [lsum_ext fun p => lsum_smul_right (tie (D.a i) (D.a j)) (fun q => sm ((D.page i p).val = (D.page j q).val)) (List.finRange n), lsum_smul_right]
  rw [lsum_ext h, lsum_tie D.a D.a_inj fun j => lsum (fun p => lsum (fun q => sm ((D.page i p).val = (D.page j q).val)) (List.finRange n)) (List.finRange n)]
theorem sum_sb : lsum (fun i => lsum (fun j => lsum (fun p => lsum (fun q => sm ((D.page i p).val = (D.page j q).val) * tie (D.b p) (D.b q)) (List.finRange n)) (List.finRange n)) (List.finRange m)) (List.finRange m) = sb D := by
  unfold sb
  refine lsum_ext (fun i => lsum_ext (fun j => lsum_ext (fun p => ?_) _) _) _
  rw [lsum_tie D.b D.b_inj fun q => sm ((D.page i p).val = (D.page j q).val)]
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
theorem copies (C : Cert) (hC : certOK C k) (hm : 0 < m) (hn : 0 < n) (hL : 0 < L) :
    (L : Int) * (2 * C.B * (m * m * (n * n)) - C.A * (4 * (crossings D : Int) + (sa D + sb D - m * n))) ≤ 12 * MM C k * (m * (n * n) + m * m * n) := by
  have h1 := crude C k (bx D L) (bw D L) (bc D L) (prodL (List.finRange m) (List.finRange L)) (prodL (List.finRange n) (List.finRange L)) hC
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
  have hA : (0 : Int) ≤ C.A := Int.natCast_nonneg _
  have hM : (0 : Int) ≤ MM C k := Int.natCast_nonneg _
  generalize KS (bx D L) (bw D L) (bc D L) (prodL (List.finRange m) (List.finRange L)) (prodL (List.finRange n) (List.finRange L)) = z at *
  generalize (crossings D : Int) = w at *
  generalize sa D = u at *
  generalize sb D = v at *
  generalize (C.A : Int) = A at *
  generalize (C.B : Int) = B at *
  generalize (MM C k : Int) = M at *
  generalize (m : Int) = a at *
  generalize (n : Int) = b at *
  generalize (L : Int) = l at *
  have hl2 : 0 < l * l := Int.mul_pos hL' hL'
  have hp : 0 < a * a * (b * b) * (l * l * (l * l) * (l * l) * l) := Int.mul_pos (Int.mul_pos (Int.mul_pos hm' hm') (Int.mul_pos hn' hn')) (Int.mul_pos (Int.mul_pos (Int.mul_pos hl2 hl2) hl2) hL')
  have hal : 0 ≤ a * l := Int.mul_nonneg (by omega) (by omega)
  have hbl : 0 ≤ b * l := Int.mul_nonneg (by omega) (by omega)
  have hab' : 0 ≤ M * (a * (b * b)) := Int.mul_nonneg hM (Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega)))
  have h3 : A * (a * l * (a * l) * (b * l * (b * l))) * (2 * z) ≤ A * (a * l * (a * l) * (b * l * (b * l))) * (l * l * (l * l) * (4 * w + (u + v - a * b))) :=
    Int.mul_le_mul_of_nonneg_left h2 (Int.mul_nonneg hA (Int.mul_nonneg (Int.mul_nonneg hal hal) (Int.mul_nonneg hbl hbl)))
  have key : l * (2 * B * (a * a * (b * b)) - A * (4 * w + (u + v - a * b))) ≤ 12 * (M * (a * (b * b))) + 12 * (M * (a * a * b)) := by
    apply Int.le_of_mul_le_mul_left _ hp
    have i1 : a * a * (b * b) * (l * l * (l * l) * (l * l) * l) * (l * (2 * B * (a * a * (b * b)) - A * (4 * w + (u + v - a * b)))) =
        2 * (B * ((a * l * (a * l) * (a * l) * (a * l)) * (b * l * (b * l) * (b * l) * (b * l)))) - A * (a * l * (a * l) * (b * l * (b * l))) * (l * l * (l * l) * (4 * w + (u + v - a * b))) := by grind
    have i2 : a * a * (b * b) * (l * l * (l * l) * (l * l) * l) * (12 * (M * (a * (b * b))) + 12 * (M * (a * a * b))) =
        2 * (M * (6 * (a * l * (a * l) * (a * l)) * (b * l * (b * l) * (b * l) * (b * l)) + 6 * (b * l * (b * l) * (b * l)) * (a * l * (a * l) * (a * l) * (a * l)))) := by grind
    have i3 : A * (a * l * (a * l) * (b * l * (b * l))) * (2 * z) = 2 * (A * (a * l * (a * l) * (b * l * (b * l)) * z)) := by grind
    rw [i1, i2]
    rw [i3] at h3
    omega
  have e5 : 12 * M * (a * (b * b) + a * a * b) = 12 * (M * (a * (b * b))) + 12 * (M * (a * a * b)) := by grind
  rw [e5]; omega
end

/-- The lower bound with the exact numbers of pairs of edges on the same page at the vertices. -/
theorem lower_bound_exact {m n k : Nat} (C : Cert) (hC : certOK C k) (D : BookDrawing m n k) :
    2 * (C.B : Int) * (m * m * (n * n)) ≤ C.A * (4 * (crossings D : Int) + (sa D + sb D - m * n)) := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    have h1 : sa D = 0 := rfl
    have h2 : sb D = 0 := rfl
    rw [h1, h2]
    have : 0 ≤ (C.A : Int) * (4 * (crossings D : Int) + (0 + 0)) := Int.mul_nonneg (Int.natCast_nonneg _) (by omega)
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
    have : 0 ≤ (C.A : Int) * (4 * (crossings D : Int) + (0 + 0)) := Int.mul_nonneg (Int.natCast_nonneg _) (by omega)
    simpa using this
  let Y : Nat := 12 * MM C k * (m * (n * n) + m * m * n)
  have h := copies D (Y + 1) C hC hm hn (Nat.succ_pos _)
  have eY : (Y : Int) = 12 * MM C k * (m * (n * n) + m * m * n) := by
    show ((12 * MM C k * (m * (n * n) + m * m * n) : Nat) : Int) = _
    simp only [Int.natCast_add, Int.natCast_mul]; rfl
  rw [← eY] at h
  generalize 2 * (C.B : Int) * (m * m * (n * n)) = p at *
  generalize (C.A : Int) * (4 * (crossings D : Int) + (sa D + sb D - m * n)) = q at *
  apply Int.le_of_not_gt
  intro hgt
  have h2 := Int.mul_le_mul_of_nonneg_left (show 1 ≤ p - q by omega) (Int.natCast_nonneg (Y + 1))
  rw [Int.mul_one] at h2
  have := Int.le_trans h2 h
  omega
theorem sm_le (q : Prop) [Decidable q] : sm q ≤ 1 := by unfold sm; split <;> omega
theorem sa_le {m n k : Nat} (D : BookDrawing m n k) : sa D ≤ m * (n * n) := by
  have h := lsum_mono (L := List.finRange m) fun i _ => lsum_mono (L := List.finRange n) fun p _ => lsum_mono (L := List.finRange n) fun q _ => sm_le ((D.page i p).val = (D.page i q).val)
  simp only [lsum_const, List.length_finRange] at h
  have e : (m : Int) * (n * n) = 1 * n * n * m := by grind
  rw [e]; exact h
theorem sb_le {m n k : Nat} (D : BookDrawing m n k) : sb D ≤ m * m * n := by
  have h := lsum_mono (L := List.finRange m) fun i _ => lsum_mono (L := List.finRange m) fun j _ => lsum_mono (L := List.finRange n) fun p _ => sm_le ((D.page i p).val = (D.page j p).val)
  simp only [lsum_const, List.length_finRange] at h
  have e : (m : Int) * m * n = 1 * n * m * m := by grind
  rw [e]; exact h
/-- The lower bound for all `m` and `n`: with `β = B / (2 A)`, every `k`-page drawing of `K_{m,n}` has at least `β m² n² - m n (m + n - 1) / 4` crossings. -/
theorem lower_bound {m n k : Nat} (C : Cert) (hC : certOK C k) (D : BookDrawing m n k) :
    2 * C.B * (m * m * (n * n)) + C.A * (m * n) ≤ C.A * (4 * crossings D + m * n * (m + n)) := by
  have h := lower_bound_exact C hC D
  have a1 := sa_le D
  have b1 := sb_le D
  have h2 : (C.A : Int) * (4 * (crossings D : Int) + (sa D + sb D - m * n)) ≤ C.A * (4 * (crossings D : Int) + (m * (n * n) + m * m * n - m * n)) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg _)
  have h3 := Int.le_trans h h2
  have e : (C.A : Int) * (4 * (crossings D : Int) + (m * (n * n) + m * m * n - m * n)) = C.A * (4 * (crossings D : Int) + m * n * (m + n)) - C.A * (m * n) := by grind
  rw [e] at h3
  have h4 : (2 * C.B * (m * m * (n * n)) + C.A * (m * n) : Int) ≤ C.A * (4 * (crossings D : Int) + m * n * (m + n)) := by omega
  exact_mod_cast h4
/-- The lower bound with a constant `p / q ≤ B / (2 A)`: every `k`-page drawing of `K_{m,n}` has at least `(p / q) m² n² - m n (m + n - 1) / 4` crossings. -/
theorem lower_bound_const {m n k : Nat} (C : Cert) (hC : certOK C k) (p q : Nat) (hA : 0 < C.A) (hpq : 2 * p * C.A ≤ q * C.B) (D : BookDrawing m n k) :
    4 * p * (m * m * (n * n)) + q * (m * n) ≤ q * (4 * crossings D + m * n * (m + n)) := by
  have h := lower_bound C hC D
  generalize m * m * (n * n) = X at *
  generalize m * n * (m + n) = Y at *
  generalize m * n = Z at *
  generalize crossings D = w at *
  have h1 := Nat.mul_le_mul_left q h
  have h2 := Nat.mul_le_mul_right (2 * X) hpq
  apply Nat.le_of_mul_le_mul_left _ hA
  have e1 : C.A * (4 * p * X + q * Z) = 2 * p * C.A * (2 * X) + q * (C.A * Z) := by grind
  have e2 : q * (2 * C.B * X + C.A * Z) = q * C.B * (2 * X) + q * (C.A * Z) := by grind
  have e3 : q * (C.A * (4 * w + Y)) = C.A * (q * (4 * w + Y)) := by grind
  rw [e1, ← e3]
  rw [e2] at h1
  omega
/-- the parts of `certOK` as one computation for every cyclic order -/
theorem certOK_of (C : Cert) (k : Nat) (h : shortC C = true) (h0 : ∀ w, w ∈ ten → okB C w = true ∧ okK C k w = true) (c0 : okW C 0 = true) (c1 : okW C 1 = true) (c2 : okW C 2 = true) (c3 : okW C 3 = true) (c4 : okW C 4 = true)
    (c5 : okW C 5 = true) (c6 : okW C 6 = true) (c7 : okW C 7 = true) (c8 : okW C 8 = true) (c9 : okW C 9 = true) : certOK C k := by
  refine ⟨h, fun w hw => ⟨?_, h0 w hw⟩⟩
  simp only [ten, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c0
  · exact c1
  · exact c2
  · exact c3
  · exact c4
  · exact c5
  · exact c6
  · exact c7
  · exact c8
  · exact c9
end BookCrossing.OnePage
