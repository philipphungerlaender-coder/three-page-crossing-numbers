import BookCrossing.Near.Global
import BookCrossing.Any.Defs
/-!
# Every good drawing is close to the normal drawing on the whole, for all `m` and `n`

As the second part of `Near/Global.lean`, with `a` and `b` equal to a third of `m` and `n`, rounded up.
-/
namespace BookCrossing.Struct
open BookCrossing BookCrossing.Num BookCrossing.Flag BookCrossing.Stable

section
variable {n : Nat}
/-- a class without at least one 24th of all indices, plus few exceptions, has at most nine tenths of a third of all indices -/
theorem part_small_any {m a : Nat} (hm : m ≤ 3 * a) (S Bad Cl R : Fin m → Prop) (h : ∀ x, S x → Bad x ∨ (Cl x ∧ ¬ R x)) (h1 : m ≤ 24 * cn (fun x => Cl x ∧ R x)) (h2 : 100 * (3 * cn Cl) ≤ 100 * m + m) (h3 : 1000 * cn Bad ≤ m) :
    10 * cn S ≤ 9 * a := by
  have a1 := Nat.le_trans (cn_mono h) (cn_or Bad fun x => Cl x ∧ ¬ R x)
  have a2 := cn_split Cl R
  omega
/-- the size of a class that differs from another one only by few exceptions -/
theorem size_close_any {m a L E K : Nat} (hm : m ≤ 3 * a) (hm2 : 3 * a ≤ m + 2) (hLa : 2 * L ≤ a) (S Bad Cl : Fin m → Prop) (h : ∀ x, ¬ Bad x → (S x ↔ Cl x)) (hL : 6 * L ≤ E) (hK : 9 * L ≤ K)
    (h1 : E * (3 * cn Cl) ≤ E * m + m) (h2 : E * m ≤ E * (3 * cn Cl) + m) (h3 : K * cn Bad ≤ m) :
    L * cn S ≤ L * a + a ∧ L * a ≤ L * cn S + a := by
  have a1 : cn S ≤ cn Bad + cn Cl := Nat.le_trans (cn_mono fun x hx => by
    by_cases b : Bad x
    · exact Or.inl b
    · exact Or.inr ((h x b).1 hx)) (cn_or Bad Cl)
  have a2 : cn Cl ≤ cn Bad + cn S := Nat.le_trans (cn_mono fun x hx => by
    by_cases b : Bad x
    · exact Or.inl b
    · exact Or.inr ((h x b).2 hx)) (cn_or Bad S)
  have b1 : 6 * (L * (3 * cn Cl)) ≤ 6 * (L * m) + m := by
    by_cases k : 3 * cn Cl ≤ m
    · have := Nat.mul_le_mul_left L k; omega
    · obtain ⟨d, hd⟩ := Nat.le.dest (Nat.le_of_not_le k)
      rw [← hd] at h1 ⊢
      have e3 := Nat.mul_le_mul_right d hL
      have e4 : 6 * L * d = 6 * (L * d) := Nat.mul_assoc _ _ _
      simp only [Nat.mul_add] at h1 ⊢
      omega
  have b2 : 6 * (L * m) ≤ 6 * (L * (3 * cn Cl)) + m := by
    by_cases k : m ≤ 3 * cn Cl
    · have := Nat.mul_le_mul_left L k; omega
    · obtain ⟨d, hd⟩ := Nat.le.dest (Nat.le_of_not_le k)
      have e3 := Nat.mul_le_mul_right d hL
      have e4 : 6 * L * d = 6 * (L * d) := Nat.mul_assoc _ _ _
      have h2' : E * (3 * cn Cl + d) ≤ E * (3 * cn Cl) + m := by rw [hd]; exact h2
      have g : 6 * (L * (3 * cn Cl + d)) ≤ 6 * (L * (3 * cn Cl)) + m := by
        simp only [Nat.mul_add] at h2' ⊢
        omega
      rw [hd] at g; exact g
  have b3 : 9 * (L * cn Bad) ≤ m := by
    have e3 := Nat.mul_le_mul_right (cn Bad) hK
    have e4 : 9 * L * cn Bad = 9 * (L * cn Bad) := Nat.mul_assoc _ _ _
    omega
  have c1 := Nat.mul_le_mul_left L a1
  have c2 := Nat.mul_le_mul_left L a2
  have c3 := Nat.mul_le_mul_left L hm
  have c4 := Nat.mul_le_mul_left L hm2
  have c5 : L * (3 * cn Cl) = 3 * (L * cn Cl) := Nat.mul_left_comm _ _ _
  have c6 : L * (3 * a) = 3 * (L * a) := Nat.mul_left_comm _ _ _
  rw [Nat.mul_add] at c1 c2 c4
  omega
theorem bal100_any {m E c : Nat} (hE : 100 ≤ E) (h : E * (3 * c) ≤ E * m + m) : 100 * (3 * c) ≤ 100 * m + m := by
  by_cases k : 3 * c ≤ m
  · omega
  · obtain ⟨d, hd⟩ := Nat.le.dest (Nat.le_of_not_le k)
    rw [← hd, Nat.mul_add] at h
    have e3 := Nat.mul_le_mul_right d hE
    omega
end

section
variable {m n a b : Nat} {D : BookDrawing m n 3} {T : Nat → Fin m} {W : Nat → Fin n} {bad : Fin m → Fin n → Prop} {badY : Fin n → Prop}
/-- the exceptional vertices of the first part -/
def badX_any (D : BookDrawing m n 3) (W : Nat → Fin n) (x : Fin m) : Prop := ¬ secA D W x = 2 * pg D x (W 0) + 1

theorem few_badX_any {K : Nat} (F : Frame D T W bad badY) (L : Line D T W) (hn : 0 < n) (c2 : K * (sumFin m fun x => cn (bad x)) ≤ m * n) (c3 : ∀ x y, badY y → bad x y) : K * cn (badX_any D W) ≤ m := by
  have h1 : ∀ x, badX_any D W x → n ≤ cn (bad x) := by
    intro x hx
    have h2 : cn (fun _ : Fin n => True) ≤ cn (bad x) := cn_mono fun y _ => Classical.byContradiction fun h => hx (goodX F L h fun k => h (c3 x y k)).1
    rw [cn_true] at h2; exact h2
  have h3 := sum_ge (fun x => cn (bad x)) n h1
  have h4 := Nat.le_trans (Nat.mul_le_mul_left K h3) c2
  rw [← Nat.mul_assoc] at h4
  exact Nat.le_of_mul_le_mul_right h4 (by omega)

theorem lowA_any {E K : Nat} (hm3 : m ≤ 3 * a) (L : Line D T W) (hE : 100 ≤ E) (hK : 1000 ≤ K) (hp : ∀ i j, i < 3 → j < 3 → pg D (T i) (W j) = (i + j) % 3) (hB : BalB D E (W 0)) (c1 : K * cn (badX_any D W) ≤ m) {c : Nat} (hc : c < 3) (hm : MidA D (W 0) (T c)) :
    10 * cn (fun s => secA D W s = 2 * c + 1 ∧ D.a s < D.a (T c)) ≤ 9 * a ∧ 10 * cn (fun s => secA D W s = 2 * c + 1 ∧ D.a (T c) < D.a s) ≤ 9 * a := by
  have hc0 : pg D (T c) (W 0) = c := by rw [hp c 0 hc (by decide)]; omega
  have hm' := mid_part (c := fun x => pg D x (W 0)) hm hc0
  have p0 := L.p0
  have h2 := bal100_any hE (hB c hc).1
  have h3 := few1000 hK c1
  have cl : ∀ s, secA D W s = 2 * c + 1 → badX_any D W s ∨ pg D s (W 0) = c := by
    intro s h
    by_cases k : badX_any D W s
    · exact Or.inl k
    · have k : secA D W s = 2 * pg D s (W 0) + 1 := Classical.byContradiction k
      right; omega
  constructor
  · refine part_small_any hm3 _ (badX_any D W) (fun s => pg D s (W 0) = c) (fun s => Cyc (D.b (W 0)) (D.a (T c)) (D.a s)) (fun s hs => ?_) ?_ h2 h3
    · rcases cl s hs.1 with k | k
      · exact Or.inl k
      · refine Or.inr ⟨k, ?_⟩
        have := hs.2
        rw [p0, cyc0]; omega
    · exact hm'.2
  · refine part_small_any hm3 _ (badX_any D W) (fun s => pg D s (W 0) = c) (fun s => Cyc (D.b (W 0)) (D.a s) (D.a (T c))) (fun s hs => ?_) ?_ h2 h3
    · rcases cl s hs.1 with k | k
      · exact Or.inl k
      · refine Or.inr ⟨k, ?_⟩
        have := hs.2
        rw [p0, cyc0]; omega
    · exact hm'.1

/-- a good vertex of the second part, seen from `T t` -/
theorem classB_any (F : Frame D T W bad badY) (L : Line D T W) {t : Nat} (ht : t < 3) {v : Fin n} {c : Nat} (h : secB D T v / 2 % 3 = c) : badY v ∨ pg D (T t) v = (t + c) % 3 := by
  by_cases k : badY v
  · exact Or.inl k
  · obtain ⟨g1, g2⟩ := goodY F L k
    right; rw [g2 t ht, ← g1, h]
theorem T_cases_any (T : Nat → Fin m) (D : BookDrawing m n 3) {t : Nat} (ht : t < 3) : D.a (T t) = D.a (T 0) ∨ D.a (T t) = D.a (T 1) ∨ D.a (T t) = D.a (T 2) := by
  have : t = 0 ∨ t = 1 ∨ t = 2 := by omega
  rcases this with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

section
variable {E K t : Nat} (hn3 : n ≤ 3 * b) (F : Frame D T W bad badY) (L : Line D T W) (ht : t < 3) (hE : 100 ≤ E) (hK : 1000 ≤ K) (hp : ∀ i j, i < 3 → j < 3 → pg D (T i) (W j) = (i + j) % 3) (hA : BalA D E (T t)) (c1 : K * cn badY ≤ n)
include hn3 F L ht hE hK hp hA c1
theorem lowB_any {c : Nat} (hc : c = 1 ∨ c = 2) (hm : MidB D (T t) (W c)) :
    10 * cn (fun v => secB D T v = 2 * c ∧ D.b v < D.b (W c)) ≤ 9 * b ∧ 10 * cn (fun v => secB D T v = 2 * c ∧ D.b (W c) < D.b v) ≤ 9 * b := by
  have hm' := mid_part (c := fun y => pg D (T t) y) hm (hp t c ht (by omega))
  have h2 := bal100_any hE (hA ((t + c) % 3) (Nat.mod_lt _ (by decide))).1
  have h3 := few1000 hK c1
  have hT := T_cases_any T D ht
  constructor
  · refine part_small_any hn3 _ badY (fun v => pg D (T t) v = (t + c) % 3) (fun v => Cyc (D.a (T t)) (D.b (W c)) (D.b v)) (fun v hv => ?_) hm'.2 h2 h3
    rcases classB_any F L ht (v := v) (c := c) (by rw [hv.1]; omega) with k | k
    · exact Or.inl k
    · refine Or.inr ⟨k, ?_⟩
      have cb := secB_cases L v
      obtain ⟨p0, p1, p2, p3, p4, p5⟩ := L
      obtain ⟨hv1, hv2⟩ := hv
      unfold Cyc
      rcases hc with rfl | rfl <;> omega
  · refine part_small_any hn3 _ badY (fun v => pg D (T t) v = (t + c) % 3) (fun v => Cyc (D.a (T t)) (D.b v) (D.b (W c))) (fun v hv => ?_) hm'.1 h2 h3
    rcases classB_any F L ht (v := v) (c := c) (by rw [hv.1]; omega) with k | k
    · exact Or.inl k
    · refine Or.inr ⟨k, ?_⟩
      have cb := secB_cases L v
      obtain ⟨p0, p1, p2, p3, p4, p5⟩ := L
      obtain ⟨hv1, hv2⟩ := hv
      unfold Cyc
      rcases hc with rfl | rfl <;> omega
theorem endB_any (hm : MidB D (T t) (W 0)) : 10 * cn (fun v => secB D T v = 0) ≤ 9 * b ∧ 10 * cn (fun v => secB D T v = 6) ≤ 9 * b := by
  have hm' := mid_part (c := fun y => pg D (T t) y) hm (hp t 0 ht (by omega))
  have h2 := bal100_any hE (hA ((t + 0) % 3) (Nat.mod_lt _ (by decide))).1
  have h3 := few1000 hK c1
  have hT := T_cases_any T D ht
  constructor
  · refine part_small_any hn3 _ badY (fun v => pg D (T t) v = (t + 0) % 3) (fun v => Cyc (D.a (T t)) (D.b v) (D.b (W 0))) (fun v hv => ?_) hm'.1 h2 h3
    rcases classB_any F L ht (v := v) (c := 0) (by rw [hv]) with k | k
    · exact Or.inl k
    · refine Or.inr ⟨k, ?_⟩
      have cb := secB_cases L v
      obtain ⟨p0, p1, p2, p3, p4, p5⟩ := L
      unfold Cyc
      omega
  · refine part_small_any hn3 _ badY (fun v => pg D (T t) v = (t + 0) % 3) (fun v => Cyc (D.a (T t)) (D.b (W 0)) (D.b v)) (fun v hv => ?_) hm'.2 h2 h3
    rcases classB_any F L ht (v := v) (c := 0) (by rw [hv]) with k | k
    · exact Or.inl k
    · refine Or.inr ⟨k, ?_⟩
      have cb := secB_cases L v
      obtain ⟨p0, p1, p2, p3, p4, p5⟩ := L
      unfold Cyc
      omega
end

theorem near_of_frame_any {L E K t : Nat} (hm : m ≤ 3 * a) (hm2 : 3 * a ≤ m + 2) (hn : n ≤ 3 * b) (hn2 : 3 * b ≤ n + 2) (hLa : 2 * L ≤ a) (hLb : 2 * L ≤ b) (F : Frame D T W bad badY) (ht : t < 3) (hb : 0 < n) (hE : 100 + 6 * L ≤ E) (hK : 1000 + 9 * L ≤ K) (hA : BalA D E (T t)) (hB : BalB D E (W 0)) (mA : ∀ i, MidA D (W 0) (T i)) (mB : ∀ j, MidB D (T t) (W j))
    (c1 : K * cn badY ≤ n) (c2 : K * (sumFin m fun x => cn (bad x)) ≤ m * n) (c3 : ∀ x y, badY y → bad x y) : GlobalAny L a b D (secB D T) (secA D W) := by
  have hy : ∃ y, ¬ badY y := by
    have h : cn badY < cn fun _ : Fin n => True := by
      rw [cn_true]
      have := few1000 (by omega : 1000 ≤ K) c1
      omega
    obtain ⟨y, -, hy⟩ := cn_exists_not h
    exact ⟨y, hy⟩
  obtain ⟨Ln, hp⟩ := line_of F hy
  have cX := few_badX_any F Ln hb c2 c3
  have cb := secB_cases Ln
  have ca := secA_cases Ln
  have low := fun c (hc : c < 3) => lowA_any hm Ln (by omega : 100 ≤ E) (by omega : 1000 ≤ K) hp hB cX hc (mA c)
  have lb1 := lowB_any hn F Ln ht (by omega : 100 ≤ E) (by omega : 1000 ≤ K) hp hA c1 (Or.inl rfl) (mB 1)
  have lb2 := lowB_any hn F Ln ht (by omega : 100 ≤ E) (by omega : 1000 ≤ K) hp hA c1 (Or.inr rfl) (mB 2)
  have lb0 := endB_any hn F Ln ht (by omega : 100 ≤ E) (by omega : 1000 ≤ K) hp hA c1 (mB 0)
  -- the sum of the exceptions
  have sum : ∀ Q : Fin n → Fin m → Prop, (∀ v s, Q v s → bad s v) → L * (sumFin n fun v => cn (Q v)) ≤ a * b := by
    intro Q hQ
    have h1 : (sumFin n fun v => cn (Q v)) = sumFin m fun s => cn fun v => Q v s := cn_comm Q
    have h2 := sum_le fun s : Fin m => cn_mono fun v : Fin n => hQ v s
    rw [← h1] at h2
    have h3 := Nat.le_trans (Nat.mul_le_mul_left K h2) c2
    have h4 := Nat.mul_le_mul_right (sumFin n fun v => cn (Q v)) (by omega : 9 * L ≤ K)
    have e1 : 9 * L * (sumFin n fun v => cn (Q v)) = 9 * (L * (sumFin n fun v => cn (Q v))) := Nat.mul_assoc _ _ _
    have e2 : 3 * a * (3 * b) = 9 * (a * b) := by grind
    have e3 : m * n ≤ 3 * a * (3 * b) := Nat.mul_le_mul hm hn
    omega
  have goodB : ∀ v s, ¬ bad s v → off D (secB D T) (secA D W) v s = 0 ∧ ¬ inv D (secB D T) (secA D W) v s := by
    intro v s h
    have h0 : ¬ badY v := fun k => h (c3 s v k)
    obtain ⟨g1, g2, g3⟩ := goodX F Ln h h0
    obtain ⟨g4, -⟩ := goodY F Ln h0
    refine ⟨?_, g3⟩
    unfold off gb ga
    rw [g4, g1]
    have g2 : (D.page s v).val = _ := g2
    rw [g2]
    have := pg_lt D s (W 0)
    have := pg_lt D (T 0) v
    omega
  refine ⟨fun v => ?_, fun s => ?_, fun v w h => ?_, fun s s' h => ?_, fun v s h => ?_, fun v s h => ?_, fun i hi => ?_, fun j hj => ?_, ?_, ?_, fun v => ?_, fun s => ?_⟩
  · have := cb v; omega
  · have := ca s; omega
  · have := cb v
    have := cb w
    obtain ⟨p0, p1, p2, p3, p4, p5⟩ := Ln
    omega
  · have := ca s
    have := ca s'
    obtain ⟨p0, p1, p2, p3, p4, p5⟩ := Ln
    omega
  · have := cb v
    have := ca s
    obtain ⟨p0, p1, p2, p3, p4, p5⟩ := Ln
    omega
  · have := cb v
    have := ca s
    obtain ⟨p0, p1, p2, p3, p4, p5⟩ := Ln
    omega
  · rw [count_eq]
    refine size_close_any hm hm2 hLa _ (badX_any D W) (fun s => pg D s (W 0) = i) (fun s hs => ?_) (by omega : 6 * L ≤ E) (by omega : 9 * L ≤ K) (hB i hi).1 (hB i hi).2 cX
    have hs : secA D W s = 2 * pg D s (W 0) + 1 := Classical.byContradiction hs
    unfold ga; omega
  · rw [count_eq]
    refine size_close_any hn hn2 hLb _ badY (fun v => pg D (T t) v = (t + j) % 3) (fun v hv => ?_) (by omega : 6 * L ≤ E) (by omega : 9 * L ≤ K) (hA _ (Nat.mod_lt _ (by decide))).1 (hA _ (Nat.mod_lt _ (by decide))).2 c1
    obtain ⟨g1, g2⟩ := goodY F Ln hv
    have := pg_lt D (T 0) v
    rw [g2 t ht]
    unfold gb; omega
  · simp only [count_eq]
    exact sum _ fun v s h => Classical.byContradiction fun k => h (goodB v s k).1
  · simp only [count_eq]
    exact sum _ fun v s h => Classical.byContradiction fun k => (goodB v s k).2 h
  · rw [count_eq]
    have go : ∀ R : Fin m → Prop, 10 * cn R ≤ 9 * a → (∀ s, inv D (secB D T) (secA D W) v s → R s) → 10 * cn (fun s => inv D (secB D T) (secA D W) v s) ≤ 9 * a :=
      fun R h1 h2 => Nat.le_trans (Nat.mul_le_mul_left 10 (cn_mono h2)) h1
    obtain ⟨p0, p1, p2, p3, p4, p5⟩ := Ln
    unfold inv at go ⊢
    rcases cb v with ⟨e, h⟩ | ⟨e, h1, h2⟩ | ⟨e, h1, h2⟩ | ⟨e, h⟩ <;> rw [e] at go ⊢
    · exact go _ (low 0 (by decide)).1 fun s hs => by have := ca s; omega
    · by_cases k : D.b v < D.b (W 1)
      · exact go _ (low 0 (by decide)).2 fun s hs => by have := ca s; omega
      · exact go _ (low 1 (by decide)).1 fun s hs => by have := ca s; omega
    · by_cases k : D.b v < D.b (W 2)
      · exact go _ (low 1 (by decide)).2 fun s hs => by have := ca s; omega
      · exact go _ (low 2 (by decide)).1 fun s hs => by have := ca s; omega
    · exact go _ (low 2 (by decide)).2 fun s hs => by have := ca s; omega
  · rw [count_eq]
    have go : ∀ R : Fin n → Prop, 10 * cn R ≤ 9 * b → (∀ v, inv D (secB D T) (secA D W) v s → R v) → 10 * cn (fun v => inv D (secB D T) (secA D W) v s) ≤ 9 * b :=
      fun R h1 h2 => Nat.le_trans (Nat.mul_le_mul_left 10 (cn_mono h2)) h1
    obtain ⟨p0, p1, p2, p3, p4, p5⟩ := Ln
    unfold inv at go ⊢
    rcases ca s with ⟨e, h⟩ | ⟨e, h1, h2⟩ | ⟨e, h⟩ <;> rw [e] at go ⊢
    · by_cases k : D.a s < D.a (T 0)
      · exact go _ lb0.1 fun v hv => by have := cb v; omega
      · exact go _ lb1.1 fun v hv => by have := cb v; omega
    · by_cases k : D.a s < D.a (T 1)
      · exact go _ lb1.2 fun v hv => by have := cb v; omega
      · exact go _ lb2.1 fun v hv => by have := cb v; omega
    · by_cases k : D.a s < D.a (T 2)
      · exact go _ lb2.2 fun v hv => by have := cb v; omega
      · exact go _ lb0.2 fun v hv => by have := cb v; omega
end
end BookCrossing.Struct

namespace BookCrossing.Stable
open BookCrossing BookCrossing.Struct
/-- **Step 4a for all `m` and `n`.** Every drawing with at most as many crossings as the construction is close to the normal drawing on the whole. -/
theorem exists_global_any (L : Nat) : ∃ N : Nat, ∀ m n a b : Nat, N ≤ a → N ≤ b → m ≤ 3 * a → 3 * a ≤ m + 2 → n ≤ 3 * b → 3 * b ≤ n + 2 → ∀ D : BookDrawing m n 3,
    crossings D ≤ (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) →
    ∃ (D' : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat), crossings D' = crossings D ∧ GlobalAny L a b D' sb sa := by
  obtain ⟨N, hN⟩ := exists_frame (100 + 6 * L) (1000 + 9 * L) (by omega)
  refine ⟨N + 2 * L + 1, fun m n a b ha hb hm hm2 hn hn2 D hD => ?_⟩
  obtain ⟨D', T, W, t, bad, badY, e, F, ht, hA, hB, mA, mB, c1, c2, c3⟩ := hN m n (by omega) (by omega) D hD
  exact ⟨D', _, _, e, near_of_frame_any hm hm2 hn hn2 (by omega) (by omega) F ht (by omega) (Nat.le_refl _) (Nat.le_refl _) hA hB mA mB c1 c2 c3⟩
end BookCrossing.Stable
