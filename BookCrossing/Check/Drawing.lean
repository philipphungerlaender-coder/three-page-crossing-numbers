import BookCrossing.Check.Types
import BookCrossing.Defs
/-! From drawings to lists of types. -/
namespace BookCrossing

theorem sumFin_congr {n : Nat} {F G : Fin n → Nat} (h : ∀ i, F i = G i) : sumFin n F = sumFin n G := by
  have : F = G := funext h
  rw [this]
theorem sumFin_last (n : Nat) (F : Fin (n + 1) → Nat) : sumFin (n + 1) F = sumFin n (fun i => F i.castSucc) + F (Fin.last n) := by
  simp only [sumFin, List.finRange_succ_last, List.map_append, List.map_map, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  rfl
theorem sumFin_eq_sumN (n : Nat) (F : Nat → Nat) : (sumFin n fun i => F i.val) = Num.sumN n F := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumFin_last]
    simp only [Num.sumN, ← ih]
    rfl
theorem sumFin_add (n : Nat) (F G : Fin n → Nat) : sumFin n (fun i => F i + G i) = sumFin n F + sumFin n G := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumFin_last, ih]; omega
theorem sumFin_zero (n : Nat) : sumFin n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumFin_last, ih]
theorem sumFin_comm (m n : Nat) (F : Fin m → Fin n → Nat) : sumFin m (fun i => sumFin n fun j => F i j) = sumFin n fun j => sumFin m fun i => F i j := by
  induction m with
  | zero => exact (sumFin_zero n).symm
  | succ m ih => simp only [sumFin_last m, ih, sumFin_add]

/-- The vertices of the first part can be numbered from left to right; sums do not change. -/
theorem exists_sorting {m : Nat} (a : Fin m → Nat) (inj : ∀ i j, a i = a j → i = j) :
    ∃ σ : Fin m → Fin m, (∀ r r', r < r' → a (σ r) < a (σ r')) ∧ ∀ F : Fin m → Nat, sumFin m (fun r => F (σ r)) = sumFin m F := by
  let le : Fin m → Fin m → Bool := fun i j => decide (a i ≤ a j)
  let L := (List.finRange m).mergeSort le
  have hp : L.Perm (List.finRange m) := List.mergeSort_perm _ _
  have hs : L.Pairwise (fun i j => le i j = true) := List.pairwise_mergeSort (le := le)
    (fun x y z h1 h2 => by simp only [le, decide_eq_true_eq] at *; omega)
    (fun x y => by simp only [le, Bool.or_eq_true, decide_eq_true_eq]; omega) _
  have hl : L.length = m := by rw [hp.length_eq, List.length_finRange]
  have hn : L.Nodup := hp.nodup_iff.mpr (List.nodup_finRange m)
  refine ⟨fun r => L[r.val]'(by rw [hl]; exact r.isLt), ?_, ?_⟩
  · intro r r' hr
    have h1 := (List.pairwise_iff_getElem.mp hs) r.val r'.val (by rw [hl]; exact r.isLt) (by rw [hl]; exact r'.isLt) hr
    have h2 := (List.pairwise_iff_getElem.mp hn) r.val r'.val (by rw [hl]; exact r.isLt) (by rw [hl]; exact r'.isLt) hr
    simp only [le, decide_eq_true_eq] at h1
    rcases Nat.lt_or_eq_of_le h1 with h | h
    · exact h
    · exact absurd (inj _ _ h) h2
  · intro F
    have e : (List.finRange m).map (fun r => F (L[r.val]'(by rw [hl]; exact r.isLt))) = L.map F := by
      apply List.ext_getElem
      · simp [hl]
      · intro i h1 h2; simp
    show ((List.finRange m).map _).sum = _
    rw [e]
    exact (hp.map F).sum_nat

/-- Every other point has a gap number with respect to an increasing sequence. -/
theorem exists_gap : ∀ (m : Nat) (α : Fin m → Nat), (∀ r r', r < r' → α r < α r') → ∀ b : Nat, ∃ g, g ≤ m ∧ ∀ r : Fin m, α r < b ↔ r.val < g
  | 0, _, _, _ => ⟨0, Nat.le_refl _, fun r => absurd r.isLt (Nat.not_lt_zero _)⟩
  | m + 1, α, h, b => by
    by_cases hb : α (Fin.last m) < b
    · refine ⟨m + 1, Nat.le_refl _, fun r => ⟨fun _ => r.isLt, fun _ => ?_⟩⟩
      by_cases e : r = Fin.last m
      · rw [e]; exact hb
      · have : r < Fin.last m := by
          have h1 := r.isLt
          have h2 : r.val ≠ m := fun h3 => e (Fin.ext h3)
          show r.val < m; omega
        exact Nat.lt_trans (h _ _ this) hb
    · obtain ⟨g, hg, hr⟩ := exists_gap m (fun r => α r.castSucc) (fun r r' hrr => h _ _ hrr) b
      refine ⟨g, by omega, fun r => ?_⟩
      by_cases e : r.val < m
      · exact hr ⟨r.val, e⟩
      · have h1 := r.isLt
        have h2 : r = Fin.last m := Fin.ext (by show r.val = m; omega)
        constructor
        · intro h3; rw [h2] at h3; exact absurd h3 hb
        · intro h3; omega

/-! ### Sums over unordered pairs -/
def pairs {ι : Type} (F : ι → ι → Int) : List ι → Int
  | [] => 0
  | a :: L => lsum (F a) L + pairs F L

theorem dsum_eq_pairs {ι : Type} (F : ι → ι → Int) (sym : ∀ x y, F x y = F y x) : ∀ L, dsum F L = 2 * pairs F L + lsum (fun a => F a a) L
  | [] => rfl
  | a :: L => by
    have ih := dsum_eq_pairs F sym L
    simp only [dsum] at ih ⊢
    simp only [lsum, pairs]
    rw [lsum_add (fun x => F x a) (fun x => lsum (F x) L), lsum_ext (fun x => sym x a), ih]; omega

theorem pairs_mono {ι : Type} {F G : ι → ι → Int} {R : ι → ι → Prop} (h : ∀ a b, R a b → F a b ≤ G a b) : ∀ L : List ι, L.Pairwise R → pairs F L ≤ pairs G L
  | [], _ => Int.le_refl _
  | a :: L, hL => by
    rw [List.pairwise_cons] at hL
    simp only [pairs]
    exact Int.add_le_add (lsum_mono fun b hb => h a b (hL.1 b hb)) (pairs_mono h L hL.2)

theorem pairs_map {ι κ : Type} (φ : κ → ι) (F : ι → ι → Int) : ∀ L : List κ, pairs F (L.map φ) = pairs (fun a b => F (φ a) (φ b)) L
  | [] => rfl
  | a :: L => by simp only [List.map_cons, pairs, lsum_map, pairs_map φ F L]

theorem sum_eq_lsum {ι : Type} (F : ι → Nat) : ∀ L : List ι, (((L.map F).sum : Nat) : Int) = lsum (fun a => (F a : Int)) L
  | [] => rfl
  | a :: L => by simp only [List.map_cons, List.sum_cons, lsum, Int.natCast_add, sum_eq_lsum F L]

/-- the double sum over `p < q` as a sum over the pairs of a list -/
theorem sum_lt_eq_pairs {n : Nat} (F : Fin n → Fin n → Nat) : ∀ L : List (Fin n), L.Pairwise (· < ·) →
    lsum (fun p => lsum (fun q => ((if p < q then F p q else 0 : Nat) : Int)) L) L = pairs (fun p q => (F p q : Int)) L
  | [], _ => rfl
  | a :: L, h => by
    rw [List.pairwise_cons] at h
    have ih := sum_lt_eq_pairs F L h.2
    simp only [lsum, pairs]
    have h1 : lsum (fun q => ((if a < q then F a q else 0 : Nat) : Int)) L = lsum (fun q => (F a q : Int)) L :=
      lsum_congr fun q hq => by rw [ite_eq_left (h.1 q hq)]
    have h2 : lsum (fun p => ((if p < a then F p a else 0 : Nat) : Int) + lsum (fun q => ((if p < q then F p q else 0 : Nat) : Int)) L) L
        = lsum (fun p => lsum (fun q => ((if p < q then F p q else 0 : Nat) : Int)) L) L :=
      lsum_congr fun p hp => by
        have : ¬ p < a := fun h3 => absurd (h.1 p hp) (by simp only [Fin.lt_def] at *; omega)
        rw [ite_eq_right this]; simp
    rw [h1, h2, ih, ite_eq_right (Fin.lt_irrefl a)]; simp

/-! ### Crossings between two vertices of the second part -/
/-- crossings between the edges at `b p` and the edges at `b q` -/
def cr {m n k : Nat} (D : BookDrawing m n k) (p q : Fin n) : Nat :=
  sumFin m fun i => sumFin m fun j => if D.page i p = D.page j q ∧ Alternate (D.a i) (D.b p) (D.a j) (D.b q) then 1 else 0

theorem crossings_eq_pairs {m n k : Nat} (D : BookDrawing m n k) : ((crossings D : Nat) : Int) = pairs (fun p q => (cr D p q : Int)) (List.finRange n) := by
  rw [← sum_lt_eq_pairs (cr D) _ (List.pairwise_lt_finRange n)]
  simp only [crossings, sumFin, sum_eq_lsum]
  rfl

theorem alternate_symm {x y u v : Nat} (_ : x ≠ y) (_ : u ≠ v) (_ : x ≠ v) (_ : u ≠ y) (_ : y ≠ v) : Alternate x y u v ↔ Alternate u v x y := by
  unfold Alternate; omega

theorem cr_symm {m n k : Nat} (D : BookDrawing m n k) {p q : Fin n} (hpq : p ≠ q) : cr D p q = cr D q p := by
  rw [cr, cr, sumFin_comm]
  apply sumFin_congr; intro j
  apply sumFin_congr; intro i
  have h := alternate_symm (D.ab i p) (D.ab j q) (D.ab i q) (D.ab j p) (fun e => hpq (D.b_inj _ _ e))
  by_cases e : D.page i p = D.page j q
  · by_cases e2 : Alternate (D.a i) (D.b p) (D.a j) (D.b q)
    · rw [ite_eq_left ⟨e, e2⟩, ite_eq_left ⟨e.symm, h.mp e2⟩]
    · rw [ite_eq_right fun h3 => e2 h3.2, ite_eq_right fun h3 => e2 (h.mpr h3.2)]
  · rw [ite_eq_right fun h3 => e h3.1, ite_eq_right fun h3 => e h3.1.symm]

namespace Check
open _root_.BookCrossing.Num (K cnt sumN sumN_le sumN_congr)

/-- type of the vertex `b p`: `σ` numbers the vertices of the first part from left to right -/
def tyOf {m n : Nat} (D : BookDrawing m n 3) (σ : Fin m → Fin m) (g : Fin m) (p : Fin n) : Ty m := ⟨g, fun r => D.page (σ r) p⟩

/-- the crossings of two vertices in the gaps `g ≤ h`, in this order on the spine -/
theorem cr_eq_cnt {m n : Nat} (D : BookDrawing m n 3) (σ : Fin m → Fin m) (hσ : ∀ r r', r < r' → D.a (σ r) < D.a (σ r'))
    (hs : ∀ F : Fin m → Nat, sumFin m (fun r => F (σ r)) = sumFin m F) {p q : Fin n} (hpq : D.b p < D.b q) {g h : Nat}
    (gp : ∀ r : Fin m, D.a (σ r) < D.b p ↔ r.val < g) (gq : ∀ r : Fin m, D.a (σ r) < D.b q ↔ r.val < h) (x y : Fin m) :
    cr D p q = cnt m g h (tyOf D σ x p).fn (tyOf D σ y q).fn := by
  have e0 : cnt m g h (tyOf D σ x p).fn (tyOf D σ y q).fn = sumFin m fun i => sumFin m fun j => bif ((tyOf D σ x p).fn i.val == (tyOf D σ y q).fn j.val) && K g h i.val j.val then 1 else 0 := by
    rw [cnt, ← sumFin_eq_sumN]
    apply sumFin_congr; intro i
    exact (sumFin_eq_sumN m fun j => bif ((tyOf D σ x p).fn i.val == (tyOf D σ y q).fn j) && K g h i.val j then 1 else 0).symm
  rw [e0, cr, ← hs fun i => sumFin m fun j => if D.page i p = D.page j q ∧ Alternate (D.a i) (D.b p) (D.a j) (D.b q) then 1 else 0]
  apply sumFin_congr; intro i
  rw [← hs fun j => if D.page (σ i) p = D.page j q ∧ Alternate (D.a (σ i)) (D.b p) (D.a j) (D.b q) then 1 else 0]
  apply sumFin_congr; intro j
  have e1 : (D.page (σ i) p = D.page (σ j) q) ↔ ((tyOf D σ x p).fn i.val = (tyOf D σ y q).fn j.val) := by
    simp only [Ty.fn, dite_eq_left i.isLt, dite_eq_left j.isLt, tyOf]; exact Fin.ext_iff
  have e2 : Alternate (D.a (σ i)) (D.b p) (D.a (σ j)) (D.b q) ↔ K g h i.val j.val = true := by
    rw [K_iff]
    have a1 := gp i; have a2 := gp j; have a3 := gq i; have a4 := gq j
    have b1 := D.ab (σ i) p; have b2 := D.ab (σ j) p; have b3 := D.ab (σ i) q; have b4 := D.ab (σ j) q
    unfold Alternate
    rcases Nat.lt_trichotomy i.val j.val with hij | hij | hij
    · have c := hσ i j hij; omega
    · have c : i = j := Fin.ext hij
      rw [c]; omega
    · have c := hσ j i hij; omega
  by_cases x1 : D.page (σ i) p = D.page (σ j) q <;> by_cases x2 : Alternate (D.a (σ i)) (D.b p) (D.a (σ j)) (D.b q)
  · rw [ite_eq_left ⟨x1, x2⟩, show ((tyOf D σ x p).fn i.val == (tyOf D σ y q).fn j.val) = true from beq_iff_eq.mpr (e1.mp x1), e2.mp x2]; rfl
  · rw [ite_eq_right fun h => x2 h.2, show K g h i.val j.val = false from Bool.eq_false_iff.mpr fun h => x2 (e2.mpr h), Bool.and_false]; rfl
  · rw [ite_eq_right fun h => x1 h.1, show ((tyOf D σ x p).fn i.val == (tyOf D σ y q).fn j.val) = false from Bool.eq_false_iff.mpr fun h => x1 (e1.mpr (beq_iff_eq.mp h))]; rfl
  · rw [ite_eq_right fun h => x1 h.1, show ((tyOf D σ x p).fn i.val == (tyOf D σ y q).fn j.val) = false from Bool.eq_false_iff.mpr fun h => x1 (e1.mpr (beq_iff_eq.mp h))]; rfl

/-- Every drawing gives a list of types that force at most as many crossings. -/
theorem exists_types_pairs {m : Nat} (hm : 0 < m) (n : Nat) (D : BookDrawing m n 3) :
    ∃ T : List (Ty m), T.length = n ∧ pairs (fun x y => (Ty.co x y : Int)) T ≤ crossings D := by
  obtain ⟨σ, hσ, hs⟩ := exists_sorting D.a D.a_inj
  have hgap := fun p => exists_gap m (fun r => D.a (σ r)) hσ (D.b p)
  let g : Fin n → Nat := fun p => Classical.choose (hgap p)
  have hg : ∀ p, g p ≤ m := fun p => (Classical.choose_spec (hgap p)).1
  have hr : ∀ p, ∀ r : Fin m, D.a (σ r) < D.b p ↔ r.val < g p := fun p => (Classical.choose_spec (hgap p)).2
  -- the gap after the last vertex is identified with the gap before the first one
  let γ : Fin n → Fin m := fun p => if h : g p < m then ⟨g p, h⟩ else ⟨0, hm⟩
  let ty : Fin n → Ty m := fun p => tyOf D σ (γ p) p
  have mono : ∀ p q, D.b p < D.b q → g p ≤ g q := by
    intro p q hpq
    rcases Nat.lt_or_ge (g q) (g p) with h | h
    · have h6 : g q < m := by have := hg p; omega
      have h1 := (hr p ⟨g q, h6⟩).mpr h
      have h2 := (hr q ⟨g q, h6⟩).mp (Nat.lt_trans h1 hpq)
      exact absurd h2 (Nat.lt_irrefl _)
    · exact h
  have ord : ∀ p q, D.b p < D.b q → Ty.co (ty p) (ty q) ≤ cr D p q := by
    intro p q hpq
    have e : cr D p q = cnt m (g p) (g q) (ty p).fn (ty q).fn := cr_eq_cnt D σ hσ hs hpq (hr p) (hr q) _ _
    rw [e]
    have hle := mono p q hpq
    unfold Ty.co
    by_cases h2 : g q < m
    · have h1 : g p < m := by omega
      have e1 : (ty p).g.val = g p := by show (γ p).val = _; simp only [γ, dite_eq_left h1]
      have e2 : (ty q).g.val = g q := by show (γ q).val = _; simp only [γ, dite_eq_left h2]
      rw [e1, e2]
      rcases Nat.lt_or_eq_of_le hle with h3 | h3
      · rw [ite_eq_left h3]; exact Nat.le_refl _
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ← h3]; exact Nat.min_le_left _ _
    · have h2' : g q = m := by have := hg q; omega
      have e2 : (ty q).g.val = 0 := by show (γ q).val = _; simp only [γ, dite_eq_right h2]
      by_cases h1 : g p < m
      · have e1 : (ty p).g.val = g p := by show (γ p).val = _; simp only [γ, dite_eq_left h1]
        rw [e1, e2, h2', cnt_wrap1]
        rcases Nat.eq_zero_or_pos (g p) with h3 | h3
        · rw [h3, ite_eq_right (Nat.lt_irrefl 0), ite_eq_right (Nat.lt_irrefl 0)]; exact Nat.min_le_right _ _
        · rw [ite_eq_right (Nat.not_lt_zero _), ite_eq_left h3]; exact Nat.le_refl _
      · have h1' : g p = m := by have := hg p; omega
        have e1 : (ty p).g.val = 0 := by show (γ p).val = _; simp only [γ, dite_eq_right h1]
        rw [e1, e2, h1', h2', cnt_wrap2, ite_eq_right (Nat.lt_irrefl 0), ite_eq_right (Nat.lt_irrefl 0)]; exact Nat.min_le_left _ _
  have two : ∀ p q : Fin n, p < q → (Ty.co (ty p) (ty q) : Int) ≤ (cr D p q : Int) := by
    intro p q hpq
    have hne : p ≠ q := Fin.ne_of_lt hpq
    rcases Nat.lt_trichotomy (D.b p) (D.b q) with h | h | h
    · exact Int.ofNat_le.mpr (ord p q h)
    · exact absurd (D.b_inj _ _ h) hne
    · rw [cr_symm D hne, Ty.co_symm]; exact Int.ofNat_le.mpr (ord q p h)
  refine ⟨(List.finRange n).map ty, by rw [List.length_map, List.length_finRange], ?_⟩
  rw [pairs_map, crossings_eq_pairs]
  exact pairs_mono two (List.finRange n) (List.pairwise_lt_finRange n)

/-- The double sum is at most twice the number of crossings plus the self-crossing numbers. -/
theorem exists_types {m : Nat} (hm : 0 < m) (s : Nat) (hself : ∀ x : Ty m, Ty.co x x ≤ s) (n : Nat) (D : BookDrawing m n 3) :
    ∃ T : List (Ty m), T.length = n ∧ dsum (fun x y => (Ty.co x y : Int)) T ≤ 2 * crossings D + s * n := by
  obtain ⟨T, h1, h2⟩ := exists_types_pairs hm n D
  refine ⟨T, h1, ?_⟩
  rw [dsum_eq_pairs _ fun x y => by rw [Ty.co_symm]]
  have h3 := lsum_mono (L := T) (F := fun x => (Ty.co x x : Int)) (G := fun _ => (s : Int)) fun x _ => Int.ofNat_le.mpr (hself x)
  rw [lsum_const, h1] at h3
  omega

/-- number of crossing pairs of edges at two copies of a vertex, if all edges are on one page -/
def selfMax (m g : Nat) : Nat := sumN m fun i => sumN m fun j => bif K g g i j then 1 else 0
theorem co_self_le {m : Nat} (x : Ty m) : Ty.co x x ≤ selfMax m x.g := by
  unfold Ty.co
  rw [ite_eq_right (Nat.lt_irrefl _), ite_eq_right (Nat.lt_irrefl _), Nat.min_self, cnt, selfMax]
  apply sumN_le; intro i _
  apply sumN_le; intro j _
  cases x.fn i == x.fn j <;> cases K x.g x.g i j <;> decide
end Check

end BookCrossing
