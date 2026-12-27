import BookCrossing.Near.Defs
import BookCrossing.Optimal.Copy
import BookCrossing.Flag.Upper
/-!
# Every vertex of an optimal drawing lies almost as in the normal drawing

If a drawing is close to the normal drawing on the whole and has the least number of crossings, then it is close to the normal drawing at every vertex.
-/
namespace BookCrossing.Stable.Star
open BookCrossing BookCrossing.Stable

theorem count_eq {n : Nat} (p : Fin n → Prop) [DecidablePred p] : ((count p : Nat) : Int) = Su fun i => ic (p i) := by
  unfold count sumFin
  rw [sum_eq_lsum]
  refine Su_ext fun i => ?_
  by_cases h : p i
  · rw [ite_eq_left h, ic_true h]; rfl
  · rw [ite_eq_right h, ic_false h]; rfl
theorem count_sum {m n : Nat} (p : Fin m → Fin n → Prop) [∀ i, DecidablePred (p i)] : ((sumFin m fun i => count (p i) : Nat) : Int) = Su fun i => Su fun j => ic (p i j) := by
  unfold sumFin
  rw [sum_eq_lsum]
  exact Su_ext fun i => count_eq (p i)
theorem exists_bound : ∀ (n : Nat) (f : Fin n → Nat), ∃ B, ∀ i, f i < B
  | 0, _ => ⟨0, fun i => i.elim0⟩
  | n + 1, f => by
    obtain ⟨B, h⟩ := exists_bound n fun i => f i.succ
    refine ⟨f 0 + 1 + B, fun i => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · omega
    · have := h j; omega

section
variable {m n L a b : Nat} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat} (h : Regular L a b D sb sa)
  {Λ : Nat} (hA : ∀ s, D.a s < Λ) (hB : ∀ v, D.b v < Λ)

/-- the drawing seen from the second part -/
def lineB : Line m n where
  P := D.b
  Q := D.a
  σ := sb
  τ := sa
  pg w s := (D.page s w).val
  hσ w := by have := h.rb w; omega
  hτ s := by have := h.ra s; omega
  par w s := by have := h.rb w; have := h.ra s; omega
  hpg w s := (D.page s w).isLt
  Pinj := D.b_inj
  Qinj := D.a_inj
  PQ w s e := D.ab s w e.symm
  oPP := h.obb
  oQQ := h.oaa
  oPQ := h.oba
  oQP w s e := h.oab w s e
  Λ := Λ
  hP := hB
  hQ := hA
/-- the drawing seen from the first part -/
def lineA : Line n m where
  P := D.a
  Q := D.b
  σ := sa
  τ := sb
  pg w s := (D.page w s).val
  hσ w := by have := h.ra w; omega
  hτ s := by have := h.rb s; omega
  par w s := by have := h.ra w; have := h.rb s; omega
  hpg w s := (D.page w s).isLt
  Pinj := D.a_inj
  Qinj := D.b_inj
  PQ w s e := D.ab w s e
  oPP := h.oaa
  oQQ := h.obb
  oPQ w s e := h.oab s w e
  oQP w s e := h.oba s w e
  Λ := Λ
  hP := hA
  hQ := hB

theorem cr_lineB (q : Fin n) : (lineB h hA hB).cr q ≤ cv D q := by
  have e : cv D q = Su fun s => Su fun t => Su fun w => Flag.kr D s t q w := by
    unfold cv KK
    rw [Su_comm]
    exact Su_ext fun s => Su_comm _
  rw [e]
  refine Su_mono fun s => Su_mono fun t => Su_mono fun w => ?_
  rcases ic_or (w ≠ q ∧ (lineB h hA hB).pg q s = (lineB h hA hB).pg w t ∧ Alternate ((lineB h hA hB).P q) ((lineB h hA hB).Q s) ((lineB h hA hB).P w) ((lineB h hA hB).Q t)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h2]
    have h3 : (D.page s q).val = (D.page t w).val := h1.2.1
    have h4 : Alternate (D.b q) (D.a s) (D.b w) (D.a t) := h1.2.2
    unfold Flag.kr Flag.ch
    rw [ite_eq_left ⟨h3, (Flag.alternate_other _ _ _ _).1 h4⟩]
    exact Int.le_refl 1
  · rw [h2]; exact kr_nonneg D s t q w
theorem cr_lineA (q : Fin m) : (lineA h hA hB).cr q ≤ cv (Flag.other D) q := by
  have e : cv (Flag.other D) q = Su fun s => Su fun t => Su fun w => Flag.kr (Flag.other D) s t q w := by
    unfold cv KK
    rw [Su_comm]
    exact Su_ext fun s => Su_comm _
  rw [e]
  refine Su_mono fun s => Su_mono fun t => Su_mono fun w => ?_
  rcases ic_or (w ≠ q ∧ (lineA h hA hB).pg q s = (lineA h hA hB).pg w t ∧ Alternate ((lineA h hA hB).P q) ((lineA h hA hB).Q s) ((lineA h hA hB).P w) ((lineA h hA hB).Q t)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h2]
    have h3 : (D.page q s).val = (D.page w t).val := h1.2.1
    have h4 : Alternate (D.a q) (D.b s) (D.a w) (D.b t) := h1.2.2
    unfold Flag.kr Flag.ch
    rw [ite_eq_left (show ((Flag.other D).page s q).val = ((Flag.other D).page t w).val ∧ Alternate ((Flag.other D).a s) ((Flag.other D).b q) ((Flag.other D).a t) ((Flag.other D).b w) from ⟨h3, (Flag.alternate_other _ _ _ _).1 h4⟩)]
    exact Int.le_refl 1
  · rw [h2]; exact kr_nonneg (Flag.other D) s t q w

include h in
theorem off_eq (v : Fin n) (s : Fin m) : off D sb sa v s ≠ 0 ↔ (D.page s v).val ≠ (sb v + sa s - 1) / 2 % 3 := by
  have h1 := h.rb v; have h2 := h.ra s; have h3 := (D.page s v).isLt
  unfold off gb ga
  rcases h1 with h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> rw [h1, h2] <;> omega
theorem offB (v : Fin n) (s : Fin m) : (lineB h hA hB).off v s ↔ off D sb sa v s ≠ 0 := (off_eq h v s).symm
theorem offA (s : Fin m) (v : Fin n) : (lineA h hA hB).off s v ↔ off D sb sa v s ≠ 0 := by
  rw [off_eq h v s]
  show (D.page s v).val ≠ (sa s + sb v - 1) / 2 % 3 ↔ _
  rw [Nat.add_comm (sa s) (sb v)]
theorem invB (v : Fin n) (s : Fin m) : ((lineB h hA hB).ivR v s ∨ (lineB h hA hB).ivL v s) ↔ inv D sb sa v s := Iff.rfl
theorem invA (s : Fin m) (v : Fin n) : ((lineA h hA hB).ivR s v ∨ (lineA h hA hB).ivL s v) ↔ inv D sb sa v s := Or.comm
theorem globB : (lineB h hA hB).Glob a b (L : Int) := by
  refine ⟨fun i hi => ?_, fun j hj => ?_, ?_, ?_⟩
  · have e : (lineB h hA hB).gM i = ((count fun s => ga sa s = i : Nat) : Int) := by
      rw [count_eq]
      refine Su_ext fun s => ic_congr ?_
      show sa s / 2 % 3 = i ↔ sa s / 2 = i
      have := h.ra s; omega
    rw [e]; have := h.sizea i hi; exact_mod_cast this
  · have e : (lineB h hA hB).gN j = ((count fun v => gb sb v = j : Nat) : Int) := by rw [count_eq]; rfl
    rw [e]; have := h.sizeb j hj; exact_mod_cast this
  · rw [Su_ext fun w => Su_ext fun t => ic_congr (offB h hA hB w t), ← count_sum]; exact_mod_cast h.total
  · rw [Su_ext fun w => Su_ext fun t => ic_congr (invB h hA hB w t), ← count_sum]; exact_mod_cast h.invtotal
theorem globA : (lineA h hA hB).Glob b a (L : Int) := by
  refine ⟨fun i hi => ?_, fun j hj => ?_, ?_, ?_⟩
  · have e : (lineA h hA hB).gM i = ((count fun v => gb sb v = i : Nat) : Int) := by rw [count_eq]; rfl
    rw [e]; have := h.sizeb i hi; exact_mod_cast this
  · have e : (lineA h hA hB).gN j = ((count fun s => ga sa s = j : Nat) : Int) := by
      rw [count_eq]
      refine Su_ext fun s => ic_congr ?_
      show sa s / 2 % 3 = j ↔ sa s / 2 = j
      have := h.ra s; omega
    rw [e]; have := h.sizea j hj; exact_mod_cast this
  · rw [Su_ext fun w => Su_ext fun t => ic_congr (offA h hA hB w t), Su_comm, ← count_sum, Int.mul_comm (b : Int) a]; exact_mod_cast h.total
  · rw [Su_ext fun w => Su_ext fun t => ic_congr (invA h hA hB w t), Su_comm, ← count_sum, Int.mul_comm (b : Int) a]; exact_mod_cast h.invtotal
end

theorem four_crossings {m n a b : Nat} (hm : m ≤ 3 * a) (hn : n ≤ 3 * b) {D : BookDrawing m n 3} (hD : ∀ D' : BookDrawing m n 3, crossings D ≤ crossings D') :
    4 * (crossings D : Int) ≤ 9 * ((a : Int) * a * (b * b)) := by
  have h1 := Nat.le_trans (hD (Flag.drawing m n)) (Flag.drawing_crossings m n)
  have h2 : ∀ k l : Nat, l ≤ 3 * k → 2 * ((l - 1) * (l - 2) / 6) ≤ 3 * (k * k) := by
    intro k l hl
    have e : (l - 1) * (l - 2) ≤ 3 * k * (3 * k) := Nat.mul_le_mul (by omega) (by omega)
    have e2 : 3 * k * (3 * k) = 9 * (k * k) := by grind
    rw [e2] at e
    omega
  have h3 := Nat.mul_le_mul (h2 a m hm) (h2 b n hn)
  have e1 : 2 * ((m - 1) * (m - 2) / 6) * (2 * ((n - 1) * (n - 2) / 6)) = 4 * ((m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6)) := by grind
  have e2 : 3 * (a * a) * (3 * (b * b)) = 9 * (a * a * (b * b)) := by grind
  rw [e1, e2] at h3
  have h4 : 4 * crossings D ≤ 9 * (a * a * (b * b)) := by omega
  exact_mod_cast h4
/-- the bound for the crossings on the edges at one vertex -/
theorem cost_bound {a b c x m n : Int} (hb : 1 ≤ b) (m0 : 0 ≤ m) (hm : m ≤ 3 * a) (hn : 3 * b ≤ n + 2) (hn2 : n ≤ 3 * b) (h1 : 4 * c ≤ 9 * (a * a * (b * b))) (h2 : n * x ≤ 2 * c + n * (m * m)) :
    2 * x ≤ 3 * (a * a * b) + 40 * (a * a) := by
  have a0 : 0 ≤ a := by omega
  have n0 : 1 ≤ n := by omega
  have aa := Int.mul_nonneg a0 a0
  have g1 : m * m ≤ 9 * (a * a) := by have := Int.mul_le_mul hm hm m0 (by omega); grind
  have g2 := Int.mul_le_mul_of_nonneg_left g1 (by omega : 0 ≤ n)
  refine Classical.byContradiction fun hx => ?_
  have g3 : 3 * (a * a * b) + 22 * (a * a) + 1 ≤ 2 * x - 18 * (a * a) := by omega
  have g4 := Int.mul_le_mul_of_nonneg_left g3 (by omega : 0 ≤ n)
  have aab := Int.mul_nonneg aa (by omega : 0 ≤ b)
  have g5 := Int.mul_nonneg (by omega : 0 ≤ n - (3 * b - 2)) (by omega : 0 ≤ 3 * (a * a * b) + 22 * (a * a) + 1)
  have g6 := Int.mul_nonneg aa (by omega : 0 ≤ b - 1)
  grind

end BookCrossing.Stable.Star

namespace BookCrossing.Stable
open BookCrossing Star
/-- **The structure at every vertex.** If an optimal drawing is close to the normal drawing on the whole, then it is close to it at every vertex. -/
theorem close_of_optimal (L : Nat) : ∃ L' N : Nat, ∀ m n a b : Nat, N ≤ a → N ≤ b → m ≤ 3 * a → 3 * a ≤ m + 2 → n ≤ 3 * b → 3 * b ≤ n + 2 → ∀ (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat),
    (∀ D' : BookDrawing m n 3, crossings D ≤ crossings D') → Regular L' a b D sb sa → Close L a b D sb sa := by
  refine ⟨2000000 * ((L + 1) * (L + 1)), 2000000 * ((L + 1) * (L + 1)), fun m n a b ha hb hm hm2 hn hn2 D sb sa hD h => ?_⟩
  obtain ⟨B1, hB1⟩ := exists_bound _ D.a
  obtain ⟨B2, hB2⟩ := exists_bound _ D.b
  have hA : ∀ s, D.a s < B1 + B2 := fun s => by have := hB1 s; omega
  have hB : ∀ v, D.b v < B1 + B2 := fun v => by have := hB2 v; omega
  have hL : L ≤ (L + 1) * (L + 1) := by have := Nat.mul_le_mul (show 1 ≤ L + 1 by omega) (Nat.le_refl (L + 1)); omega
  have hL1 : 1 ≤ (L + 1) * (L + 1) := Nat.mul_pos (by omega) (by omega)
  have a0 : 0 < a := by omega
  have b0 : 0 < b := by omega
  have hK : (1 : Int) ≤ ((L + 1 : Nat) : Int) := by omega
  have cT : ((2000000 * ((L + 1) * (L + 1)) : Nat) : Int) = 2000000 * (((L + 1 : Nat) : Int) * ((L + 1 : Nat) : Int)) := by simp only [Int.natCast_mul]; rfl
  have ha' : 2000000 * (((L + 1 : Nat) : Int) * ((L + 1 : Nat) : Int)) ≤ (a : Int) := by rw [← cT]; exact_mod_cast ha
  have hb' : 2000000 * (((L + 1 : Nat) : Int) * ((L + 1 : Nat) : Int)) ≤ (b : Int) := by rw [← cT]; exact_mod_cast hb
  have hc := four_crossings hm hn hD
  have hD2 : ∀ D' : BookDrawing n m 3, crossings (Flag.other D) ≤ crossings D' := fun D' => by
    rw [Flag.crossings_other, ← Flag.crossings_other D']; exact hD _
  have fB : ∀ v, (lineB h hA hB).Fine a b ((L + 1 : Nat) : Int) v := fun v => by
    refine (lineB h hA hB).fine hm hm2 hK ha' hb' (by rw [← cT]; exact globB h hA hB) v ?_ ?_
    · rw [Su_ext fun s => ic_congr (invB h hA hB v s), ← count_eq]; exact_mod_cast h.invb v
    · have h1 := cv_bound D hD v
      have h2 := cr_lineB h hA hB v
      have h3 := cost_bound (a := a) (b := b) (c := crossings D) (x := cv D v) (m := m) (n := n) (by omega) (by omega) (by omega) (by omega) (by omega) hc h1
      omega
  have fA : ∀ s, (lineA h hA hB).Fine b a ((L + 1 : Nat) : Int) s := fun s => by
    refine (lineA h hA hB).fine hn hn2 hK hb' ha' (by rw [← cT]; exact globA h hA hB) s ?_ ?_
    · rw [Su_ext fun v => ic_congr (invA h hA hB s v), ← count_eq]; exact_mod_cast h.inva s
    · have h1 := cv_bound (Flag.other D) hD2 s
      have h2 := cr_lineA h hA hB s
      rw [Flag.crossings_other] at h1
      have h3 := cost_bound (a := b) (b := a) (c := crossings D) (x := cv (Flag.other D) s) (m := n) (n := m) (by omega) (by omega) (by omega) (by omega) (by omega) (by rw [Int.mul_comm ((b : Int) * b)]; exact hc) h1
      omega
  -- from `L + 1` to `L`
  have down : ∀ (c x : Nat), ((L + 1 : Nat) : Int) * (c : Int) ≤ (x : Int) → L * c ≤ x := fun c x hx => by
    have h1 : (L + 1) * c ≤ x := by exact_mod_cast hx
    exact Nat.le_trans (Nat.mul_le_mul_right c (by omega)) h1
  have scale : ∀ c x : Nat, 2000000 * ((L + 1) * (L + 1)) * c ≤ 2000000 * ((L + 1) * (L + 1)) * x + x ∧ 2000000 * ((L + 1) * (L + 1)) * x ≤ 2000000 * ((L + 1) * (L + 1)) * c + x →
      L * c ≤ L * x + x ∧ L * x ≤ L * c + x := fun c x hx => by
    generalize hT : 2000000 * ((L + 1) * (L + 1)) = T at hx
    have hT2 : L ≤ T := by omega
    rcases Nat.le_total c x with h1 | h1
    · obtain ⟨d, rfl⟩ := Nat.le.dest h1
      have h2 := Nat.mul_le_mul_right d hT2
      have h3 := Nat.mul_le_mul_left L h1
      constructor
      · omega
      · have := hx.2; simp only [Nat.mul_add] at this ⊢; omega
    · obtain ⟨d, rfl⟩ := Nat.le.dest h1
      have h2 := Nat.mul_le_mul_right d hT2
      have h3 := Nat.mul_le_mul_left L h1
      constructor
      · have := hx.1; simp only [Nat.mul_add] at this ⊢; omega
      · omega
  refine ⟨h.rb, h.ra, h.obb, h.oaa, h.oba, h.oab, fun i hi => scale _ _ (h.sizea i hi), fun j hj => scale _ _ (h.sizeb j hj), fun v => ?_, fun s => ?_, fun v h8 => ?_, fun v h8 => ?_, fun s h8 => ?_, fun s h8 => ?_, ?_, fun v => ?_, fun s => ?_⟩
  · apply down
    rw [count_eq]
    refine Int.le_trans (Int.le_of_eq (congrArg _ (Su_ext fun s => ic_congr ?_))) (fB v).2.1
    rw [offB h hA hB v s]
    refine and_congr_left' ?_
    show _ ↔ (sa s + 5 - sb v) / 2 % 3 = 1
    have := h.rb v; have := h.ra s; unfold ga gb; omega
  · apply down
    rw [count_eq]
    refine Int.le_trans (Int.le_of_eq (congrArg _ (Su_ext fun v => ic_congr ?_))) (fA s).2.1
    rw [offA h hA hB s v]
    refine and_congr_left' ?_
    show _ ↔ (sb v + 5 - sa s) / 2 % 3 = 1
    have := h.rb v; have := h.ra s; unfold ga gb; omega
  · apply down
    rw [count_eq]
    refine Int.le_trans (Int.le_of_eq (congrArg _ (Su_ext fun s => ic_congr ?_))) ((fB v).2.2.1 ?_)
    · rw [offB h hA hB v s]
      refine and_congr_left' ?_
      show _ ↔ (sa s + 5 - sb v) / 2 % 3 = 0
      have := h.rb v; have := h.ra s; unfold ga gb; omega
    · have h9 : (b : Int) ≤ 8 * ((count fun w => lb D sb v w : Nat) : Int) := by exact_mod_cast h8
      rw [count_eq] at h9
      refine Int.le_trans h9 (Int.le_of_eq (congrArg _ (Su_ext fun w => ic_congr ?_)))
      show _ ↔ (sb v = sb w ∧ D.b v < D.b w ∨ sb v = sb w + 6)
      have := h.rb v; have := h.rb w; unfold lb; omega
  · apply down
    rw [count_eq]
    refine Int.le_trans (Int.le_of_eq (congrArg _ (Su_ext fun s => ic_congr ?_))) ((fB v).2.2.2 ?_)
    · rw [offB h hA hB v s]
      refine and_congr_left' ?_
      show _ ↔ (sa s + 5 - sb v) / 2 % 3 = 2
      have := h.rb v; have := h.ra s; unfold ga gb; omega
    · have h9 : (b : Int) ≤ 8 * ((count fun w => lb D sb w v : Nat) : Int) := by exact_mod_cast h8
      rw [count_eq] at h9
      refine Int.le_trans h9 (Int.le_of_eq (congrArg _ (Su_ext fun w => ic_congr ?_)))
      show _ ↔ (sb w = sb v ∧ D.b w < D.b v ∨ sb w = sb v + 6)
      have := h.rb v; have := h.rb w; unfold lb; omega
  · apply down
    rw [count_eq]
    refine Int.le_trans (Int.le_of_eq (congrArg _ (Su_ext fun v => ic_congr ?_))) ((fA s).2.2.1 ?_)
    · rw [offA h hA hB s v]
      refine and_congr_left' ?_
      show _ ↔ (sb v + 5 - sa s) / 2 % 3 = 0
      have := h.rb v; have := h.ra s; unfold ga gb; omega
    · have h9 : (a : Int) ≤ 8 * ((count fun t => la D sa s t : Nat) : Int) := by exact_mod_cast h8
      rw [count_eq] at h9
      refine Int.le_trans h9 (Int.le_of_eq (congrArg _ (Su_ext fun t => ic_congr ?_)))
      show _ ↔ (sa s = sa t ∧ D.a s < D.a t ∨ sa s = sa t + 6)
      have := h.ra s; have := h.ra t; unfold la; omega
  · apply down
    rw [count_eq]
    refine Int.le_trans (Int.le_of_eq (congrArg _ (Su_ext fun v => ic_congr ?_))) ((fA s).2.2.2 ?_)
    · rw [offA h hA hB s v]
      refine and_congr_left' ?_
      show _ ↔ (sb v + 5 - sa s) / 2 % 3 = 2
      have := h.rb v; have := h.ra s; unfold ga gb; omega
    · have h9 : (a : Int) ≤ 8 * ((count fun t => la D sa t s : Nat) : Int) := by exact_mod_cast h8
      rw [count_eq] at h9
      refine Int.le_trans h9 (Int.le_of_eq (congrArg _ (Su_ext fun t => ic_congr ?_)))
      show _ ↔ (sa t = sa s ∧ D.a t < D.a s ∨ sa t = sa s + 6)
      have := h.ra s; have := h.ra t; unfold la; omega
  · exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) h.total
  · apply down
    rw [count_eq, ← Su_ext fun s => ic_congr (invB h hA hB v s)]
    exact (fB v).1
  · apply down
    rw [count_eq, ← Su_ext fun v => ic_congr (invA h hA hB s v)]
    exact (fA s).1
end BookCrossing.Stable
