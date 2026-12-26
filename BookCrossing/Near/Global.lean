import BookCrossing.Near.Frame
import BookCrossing.Near.Defs
/-!
# Every good drawing is close to the normal drawing on the whole
-/
namespace BookCrossing.Struct
open BookCrossing BookCrossing.Num BookCrossing.Flag BookCrossing.Stable

instance (p q r : Nat) : Decidable (Cyc p q r) := by unfold Cyc; infer_instance
theorem cyc0 {p q : Nat} : Cyc 0 p q ↔ 0 < p ∧ p < q := by unfold Cyc; omega

/-- the cyclic order of three vertices of a tuple in standard position, read off from the slots -/
theorem Std.o3 {C : Cf} {q : Nat} (h : Std C q) (b d e : Nat) (k : b < 7 ∧ d < 7 ∧ e < 7 ∧ sl q b ≠ sl q d ∧ sl q d ≠ sl q e ∧ sl q b ≠ sl q e ∧ Cyc (sl q b) (sl q d) (sl q e)) : Cyc (zz C.x C.y b) (zz C.x C.y d) (zz C.x C.y e) :=
  (h.cyc b d e k.1 k.2.1 k.2.2.1 k.2.2.2.1 k.2.2.2.2.1 k.2.2.2.2.2.1).2 k.2.2.2.2.2.2

section
variable {m n : Nat} {D : BookDrawing m n 3} {T : Nat → Fin m} {W : Nat → Fin n} {bad : Fin m → Fin n → Prop} {badY : Fin n → Prop}

/-- the six vertices on the line -/
structure Line (D : BookDrawing m n 3) (T : Nat → Fin m) (W : Nat → Fin n) : Prop where
  p0 : D.b (W 0) = 0
  p1 : D.b (W 0) < D.a (T 0)
  p2 : D.a (T 0) < D.b (W 1)
  p3 : D.b (W 1) < D.a (T 1)
  p4 : D.a (T 1) < D.b (W 2)
  p5 : D.b (W 2) < D.a (T 2)
theorem sl_lt (q : Nat) {l : Nat} (h : l < 6) : sl q l = sl 0 l := by
  unfold sl; split <;> rfl
theorem sl_ok (q : Nat) {b d e : Nat} (h : b < 6 ∧ d < 6 ∧ e < 6 ∧ sl 0 b ≠ sl 0 d ∧ sl 0 d ≠ sl 0 e ∧ sl 0 b ≠ sl 0 e ∧ Cyc (sl 0 b) (sl 0 d) (sl 0 e)) :
    b < 7 ∧ d < 7 ∧ e < 7 ∧ sl q b ≠ sl q d ∧ sl q d ≠ sl q e ∧ sl q b ≠ sl q e ∧ Cyc (sl q b) (sl q d) (sl q e) := by
  rw [sl_lt q h.1, sl_lt q h.2.1, sl_lt q h.2.2.1]
  exact ⟨by omega, by omega, by omega, h.2.2.2⟩
theorem line_of (F : Frame D T W bad badY) (h : ∃ y, ¬ badY y) : Line D T W ∧ ∀ i j, i < 3 → j < 3 → pg D (T i) (W j) = (i + j) % 3 := by
  obtain ⟨y, hy⟩ := h
  have G := F.tupY y hy
  have b0 := F.b0
  have hq := G.hq
  generalize pg D (T 0) y = q at *
  have a1 : Cyc (D.b (W 0)) (D.a (T 0)) (D.b (W 1)) := G.o3 3 0 4 (sl_ok q (by decide))
  have a2 : Cyc (D.b (W 0)) (D.b (W 1)) (D.a (T 1)) := G.o3 3 4 1 (sl_ok q (by decide))
  have a3 : Cyc (D.b (W 0)) (D.a (T 1)) (D.b (W 2)) := G.o3 3 1 5 (sl_ok q (by decide))
  have a4 : Cyc (D.b (W 0)) (D.b (W 2)) (D.a (T 2)) := G.o3 3 5 2 (sl_ok q (by decide))
  rw [b0, cyc0] at a1 a2 a3 a4
  refine ⟨⟨b0, by omega, a1.2, a2.2, a3.2, a4.2⟩, fun i j hi hj => ?_⟩
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  have k := G.page i j hi hj
  rcases hj' with rfl | rfl | rfl <;> exact k

/-- sections of the vertices of the second part -/
def secB (D : BookDrawing m n 3) (T : Nat → Fin m) (v : Fin n) : Nat := if D.b v < D.a (T 0) then 0 else if D.b v < D.a (T 1) then 2 else if D.b v < D.a (T 2) then 4 else 6
def secA (D : BookDrawing m n 3) (W : Nat → Fin n) (s : Fin m) : Nat := if D.a s < D.b (W 1) then 1 else if D.a s < D.b (W 2) then 3 else 5
theorem secB_cases (L : Line D T W) (v : Fin n) : (secB D T v = 0 ∧ D.b v < D.a (T 0)) ∨ (secB D T v = 2 ∧ D.a (T 0) < D.b v ∧ D.b v < D.a (T 1)) ∨ (secB D T v = 4 ∧ D.a (T 1) < D.b v ∧ D.b v < D.a (T 2)) ∨ (secB D T v = 6 ∧ D.a (T 2) < D.b v) := by
  have h0 := D.ab (T 0) v
  have h1 := D.ab (T 1) v
  have h2 := D.ab (T 2) v
  obtain ⟨p0, p1, p2, p3, p4, p5⟩ := L
  unfold secB
  split
  · omega
  · split
    · omega
    · split <;> omega
theorem secA_cases (L : Line D T W) (s : Fin m) : (secA D W s = 1 ∧ D.a s < D.b (W 1)) ∨ (secA D W s = 3 ∧ D.b (W 1) < D.a s ∧ D.a s < D.b (W 2)) ∨ (secA D W s = 5 ∧ D.b (W 2) < D.a s) := by
  have h1 := D.ab s (W 1)
  have h2 := D.ab s (W 2)
  obtain ⟨p0, p1, p2, p3, p4, p5⟩ := L
  unfold secA
  split
  · omega
  · split <;> omega

/-- a vertex of the second part without exception -/
theorem goodY (F : Frame D T W bad badY) (L : Line D T W) {y : Fin n} (h : ¬ badY y) : secB D T y / 2 % 3 = pg D (T 0) y ∧ ∀ i, i < 3 → pg D (T i) y = (i + pg D (T 0) y) % 3 := by
  have G := F.tupY y h
  have hc := secB_cases L y
  have hq := G.hq
  obtain ⟨p0, p1, p2, p3, p4, p5⟩ := L
  refine ⟨?_, G.page3⟩
  generalize pg D (T 0) y = q at *
  have hq' : q = 0 ∨ q = 1 ∨ q = 2 := by omega
  rcases hq' with rfl | rfl | rfl
  · have a1 : Cyc (D.a (T 0)) (D.a (T 2)) (D.b y) := G.o3 0 2 6 (by decide)
    unfold Cyc at a1; omega
  · have a1 : Cyc (D.b (W 0)) (D.a (T 0)) (D.b y) := G.o3 3 0 6 (by decide)
    have a2 : Cyc (D.b (W 0)) (D.b y) (D.a (T 1)) := G.o3 3 6 1 (by decide)
    rw [p0, cyc0] at a1 a2; omega
  · have a1 : Cyc (D.b (W 0)) (D.a (T 1)) (D.b y) := G.o3 3 1 6 (by decide)
    have a2 : Cyc (D.b (W 0)) (D.b y) (D.a (T 2)) := G.o3 3 6 2 (by decide)
    rw [p0, cyc0] at a1 a2; omega

/-- a pair without exception: `x` is in the section given by its page at `W 0`, the page of the edge is normal and the order as well -/
theorem goodX (F : Frame D T W bad badY) (L : Line D T W) {x : Fin m} {y : Fin n} (h : ¬ bad x y) (hy : ¬ badY y) :
    secA D W x = 2 * pg D x (W 0) + 1 ∧ pg D x y = (pg D x (W 0) + pg D (T 0) y) % 3 ∧ ¬ inv D (secB D T) (secA D W) y x := by
  have G := F.tupX x y h
  have F1 := F.tupY y hy
  obtain ⟨gy, -⟩ := goodY F L hy
  have cb := secB_cases L y
  have ca := secA_cases L x
  have hk := pg_lt D x (W 0)
  obtain ⟨p0, p1, p2, p3, p4, p5⟩ := L
  have eq : pg D (put T (pg D x (W 0)) x 0) y = pg D (T 0) y := by
    by_cases e : pg D x (W 0) = 0
    · have g1 : pg D (put T (pg D x (W 0)) x 1) y = _ := G.page3 1 (by decide)
      have f1 : pg D (T 1) y = _ := F1.page3 1 (by decide)
      have g2 := G.hq
      have f2 := F1.hq
      have g3 : put T (pg D x (W 0)) x 1 = T 1 := by rw [e]; rfl
      rw [g3] at g1
      omega
    · have g3 : put T (pg D x (W 0)) x 0 = T 0 := by unfold put; exact ite_eq_right fun h => e h.symm
      rw [g3]
  rw [eq] at G
  have hq := G.hq
  have gp : pg D (put T (pg D x (W 0)) x (pg D x (W 0))) y = _ := G.page3 _ hk
  have gp' : put T (pg D x (W 0)) x (pg D x (W 0)) = x := by unfold put; simp
  rw [gp'] at gp
  clear eq gp' F1
  generalize pg D x (W 0) = k at *
  generalize pg D (T 0) y = q at *
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  have hq' : q = 0 ∨ q = 1 ∨ q = 2 := by omega
  have main : secA D W x = 2 * k + 1 ∧ ¬ inv D (secB D T) (secA D W) y x := by
    unfold inv
    rcases hk' with rfl | rfl | rfl
    · have s1 : Cyc (D.b (W 0)) (D.a x) (D.b (W 1)) := G.o3 3 0 4 (sl_ok q (by decide))
      rw [p0, cyc0] at s1
      rcases hq' with rfl | rfl | rfl
      · have a1 : Cyc (D.b y) (D.a x) (D.a (T 2)) := G.o3 6 0 2 (by decide)
        unfold Cyc at a1; omega
      · have a1 : Cyc (D.b (W 0)) (D.a x) (D.b y) := G.o3 3 0 6 (by decide)
        rw [p0, cyc0] at a1; omega
      · omega
    · have s1 : Cyc (D.b (W 0)) (D.b (W 1)) (D.a x) := G.o3 3 4 1 (sl_ok q (by decide))
      have s2 : Cyc (D.b (W 0)) (D.a x) (D.b (W 2)) := G.o3 3 1 5 (sl_ok q (by decide))
      rw [p0, cyc0] at s1 s2
      rcases hq' with rfl | rfl | rfl
      · omega
      · have a1 : Cyc (D.b (W 0)) (D.b y) (D.a x) := G.o3 3 6 1 (by decide)
        rw [p0, cyc0] at a1; omega
      · have a1 : Cyc (D.b (W 0)) (D.a x) (D.b y) := G.o3 3 1 6 (by decide)
        rw [p0, cyc0] at a1; omega
    · have s1 : Cyc (D.b (W 0)) (D.b (W 2)) (D.a x) := G.o3 3 5 2 (sl_ok q (by decide))
      rw [p0, cyc0] at s1
      rcases hq' with rfl | rfl | rfl
      · have a1 : Cyc (D.a (T 0)) (D.a x) (D.b y) := G.o3 0 2 6 (by decide)
        unfold Cyc at a1; omega
      · omega
      · have a1 : Cyc (D.b (W 0)) (D.b y) (D.a x) := G.o3 3 6 2 (by decide)
        rw [p0, cyc0] at a1; omega
  exact ⟨main.1, gp, main.2⟩
end

/-! ## Counting -/
section
variable {n : Nat}
theorem count_eq (p : Fin n → Prop) [DecidablePred p] : count p = cn p := by
  unfold count cn
  refine sumFin_congr fun i => ?_
  by_cases h : p i <;> simp [h]
/-- a class without at least one 24th of all indices, plus few exceptions, has at most nine tenths of a third of all indices -/
theorem part_small {a : Nat} (S Bad Cl R : Fin (3 * a) → Prop) (h : ∀ x, S x → Bad x ∨ (Cl x ∧ ¬ R x)) (h1 : 3 * a ≤ 24 * cn (fun x => Cl x ∧ R x)) (h2 : 100 * (3 * cn Cl) ≤ 100 * (3 * a) + 3 * a) (h3 : 1000 * cn Bad ≤ 3 * a) :
    10 * cn S ≤ 9 * a := by
  have a1 := Nat.le_trans (cn_mono h) (cn_or Bad fun x => Cl x ∧ ¬ R x)
  have a2 := cn_split Cl R
  omega
/-- the size of a class that differs from another one only by few exceptions -/
theorem size_close {a L E K : Nat} (S Bad Cl : Fin (3 * a) → Prop) (h : ∀ x, ¬ Bad x → (S x ↔ Cl x)) (hL : 2 * L ≤ E) (hK : 6 * L ≤ K) (h1 : E * (3 * cn Cl) ≤ E * (3 * a) + 3 * a) (h2 : E * (3 * a) ≤ E * (3 * cn Cl) + 3 * a) (h3 : K * cn Bad ≤ 3 * a) :
    L * cn S ≤ L * a + a ∧ L * a ≤ L * cn S + a := by
  have a1 : cn S ≤ cn Bad + cn Cl := Nat.le_trans (cn_mono fun x hx => by
    by_cases b : Bad x
    · exact Or.inl b
    · exact Or.inr ((h x b).1 hx)) (cn_or Bad Cl)
  have a2 : cn Cl ≤ cn Bad + cn S := Nat.le_trans (cn_mono fun x hx => by
    by_cases b : Bad x
    · exact Or.inl b
    · exact Or.inr ((h x b).2 hx)) (cn_or Bad S)
  have b1 : 2 * (L * cn Cl) ≤ 2 * (L * a) + a := by
    by_cases k : cn Cl ≤ a
    · have := Nat.mul_le_mul_left L k; omega
    · obtain ⟨d, hd⟩ := Nat.le.dest (Nat.le_of_not_le k)
      rw [← hd] at h1 ⊢
      have e1 : E * (3 * (a + d)) = E * (3 * a) + 3 * (E * d) := by grind
      have e2 : L * (a + d) = L * a + L * d := Nat.mul_add _ _ _
      have e3 := Nat.mul_le_mul_right d hL
      have e4 : 2 * L * d = 2 * (L * d) := Nat.mul_assoc _ _ _
      omega
  have b2 : 2 * (L * a) ≤ 2 * (L * cn Cl) + a := by
    by_cases k : a ≤ cn Cl
    · have := Nat.mul_le_mul_left L k; omega
    · obtain ⟨d, hd⟩ := Nat.le.dest (Nat.le_of_not_le k)
      generalize cn Cl = c at *
      subst hd
      have e1 : E * (3 * (c + d)) = E * (3 * c) + 3 * (E * d) := by grind
      have e2 : L * (c + d) = L * c + L * d := Nat.mul_add _ _ _
      have e3 := Nat.mul_le_mul_right d hL
      have e4 : 2 * L * d = 2 * (L * d) := Nat.mul_assoc _ _ _
      omega
  have b3 : 2 * (L * cn Bad) ≤ a := by
    have e3 := Nat.mul_le_mul_right (cn Bad) hK
    have e4 : 6 * L * cn Bad = 6 * (L * cn Bad) := Nat.mul_assoc _ _ _
    omega
  have c1 := Nat.mul_le_mul_left L a1
  have c2 := Nat.mul_le_mul_left L a2
  rw [Nat.mul_add] at c1 c2
  omega
theorem bal100 {a E c : Nat} (hE : 100 ≤ E) (h : E * (3 * c) ≤ E * (3 * a) + 3 * a) : 100 * (3 * c) ≤ 100 * (3 * a) + 3 * a := by
  by_cases k : c ≤ a
  · omega
  · obtain ⟨d, hd⟩ := Nat.le.dest (Nat.le_of_not_le k)
    subst hd
    have e1 : E * (3 * (a + d)) = E * (3 * a) + 3 * (E * d) := by grind
    have e3 := Nat.mul_le_mul_right d hE
    omega
theorem mid_part {m : Nat} {f c : Fin m → Nat} {z q : Nat} {x : Fin m} (h : Mid f c z x) (e : c x = q) : m ≤ 24 * cn (fun x' => c x' = q ∧ Cyc z (f x') (f x)) ∧ m ≤ 24 * cn (fun x' => c x' = q ∧ Cyc z (f x) (f x')) := by
  subst e; exact h
theorem few1000 {K c n : Nat} (hK : 1000 ≤ K) (h : K * c ≤ n) : 1000 * c ≤ n := Nat.le_trans (Nat.mul_le_mul_right c hK) h
end

section
variable {a b : Nat} {D : BookDrawing (3 * a) (3 * b) 3} {T : Nat → Fin (3 * a)} {W : Nat → Fin (3 * b)} {bad : Fin (3 * a) → Fin (3 * b) → Prop} {badY : Fin (3 * b) → Prop}
/-- the exceptional vertices of the first part -/
def badX (D : BookDrawing (3 * a) (3 * b) 3) (W : Nat → Fin (3 * b)) (x : Fin (3 * a)) : Prop := ¬ secA D W x = 2 * pg D x (W 0) + 1

theorem few_badX {K : Nat} (F : Frame D T W bad badY) (L : Line D T W) (hb : 0 < b) (c2 : K * (sumFin (3 * a) fun x => cn (bad x)) ≤ 3 * a * (3 * b)) (c3 : ∀ x y, badY y → bad x y) : K * cn (badX D W) ≤ 3 * a := by
  have h1 : ∀ x, badX D W x → 3 * b ≤ cn (bad x) := by
    intro x hx
    have h2 : cn (fun _ : Fin (3 * b) => True) ≤ cn (bad x) := cn_mono fun y _ => Classical.byContradiction fun h => hx (goodX F L h fun k => h (c3 x y k)).1
    rw [cn_true] at h2; exact h2
  have h3 := sum_ge (fun x => cn (bad x)) (3 * b) h1
  have h4 := Nat.le_trans (Nat.mul_le_mul_left K h3) c2
  rw [← Nat.mul_assoc] at h4
  exact Nat.le_of_mul_le_mul_right h4 (by omega)

theorem lowA {E K : Nat} (L : Line D T W) (hE : 100 ≤ E) (hK : 1000 ≤ K) (hp : ∀ i j, i < 3 → j < 3 → pg D (T i) (W j) = (i + j) % 3) (hB : BalB D E (W 0)) (c1 : K * cn (badX D W) ≤ 3 * a) {c : Nat} (hc : c < 3) (hm : MidA D (W 0) (T c)) :
    10 * cn (fun s => secA D W s = 2 * c + 1 ∧ D.a s < D.a (T c)) ≤ 9 * a ∧ 10 * cn (fun s => secA D W s = 2 * c + 1 ∧ D.a (T c) < D.a s) ≤ 9 * a := by
  have hc0 : pg D (T c) (W 0) = c := by rw [hp c 0 hc (by decide)]; omega
  have hm' := mid_part (c := fun x => pg D x (W 0)) hm hc0
  have p0 := L.p0
  have h2 := bal100 hE (hB c hc).1
  have h3 := few1000 hK c1
  have cl : ∀ s, secA D W s = 2 * c + 1 → badX D W s ∨ pg D s (W 0) = c := by
    intro s h
    by_cases k : badX D W s
    · exact Or.inl k
    · have k : secA D W s = 2 * pg D s (W 0) + 1 := Classical.byContradiction k
      right; omega
  constructor
  · refine part_small _ (badX D W) (fun s => pg D s (W 0) = c) (fun s => Cyc (D.b (W 0)) (D.a (T c)) (D.a s)) (fun s hs => ?_) ?_ h2 h3
    · rcases cl s hs.1 with k | k
      · exact Or.inl k
      · refine Or.inr ⟨k, ?_⟩
        have := hs.2
        rw [p0, cyc0]; omega
    · exact hm'.2
  · refine part_small _ (badX D W) (fun s => pg D s (W 0) = c) (fun s => Cyc (D.b (W 0)) (D.a s) (D.a (T c))) (fun s hs => ?_) ?_ h2 h3
    · rcases cl s hs.1 with k | k
      · exact Or.inl k
      · refine Or.inr ⟨k, ?_⟩
        have := hs.2
        rw [p0, cyc0]; omega
    · exact hm'.1

/-- a good vertex of the second part, seen from `T t` -/
theorem classB (F : Frame D T W bad badY) (L : Line D T W) {t : Nat} (ht : t < 3) {v : Fin (3 * b)} {c : Nat} (h : secB D T v / 2 % 3 = c) : badY v ∨ pg D (T t) v = (t + c) % 3 := by
  by_cases k : badY v
  · exact Or.inl k
  · obtain ⟨g1, g2⟩ := goodY F L k
    right; rw [g2 t ht, ← g1, h]
theorem T_cases (T : Nat → Fin (3 * a)) (D : BookDrawing (3 * a) (3 * b) 3) {t : Nat} (ht : t < 3) : D.a (T t) = D.a (T 0) ∨ D.a (T t) = D.a (T 1) ∨ D.a (T t) = D.a (T 2) := by
  have : t = 0 ∨ t = 1 ∨ t = 2 := by omega
  rcases this with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

section
variable {E K t : Nat} (F : Frame D T W bad badY) (L : Line D T W) (ht : t < 3) (hE : 100 ≤ E) (hK : 1000 ≤ K) (hp : ∀ i j, i < 3 → j < 3 → pg D (T i) (W j) = (i + j) % 3) (hA : BalA D E (T t)) (c1 : K * cn badY ≤ 3 * b)
include F L ht hE hK hp hA c1
theorem lowB {c : Nat} (hc : c = 1 ∨ c = 2) (hm : MidB D (T t) (W c)) :
    10 * cn (fun v => secB D T v = 2 * c ∧ D.b v < D.b (W c)) ≤ 9 * b ∧ 10 * cn (fun v => secB D T v = 2 * c ∧ D.b (W c) < D.b v) ≤ 9 * b := by
  have hm' := mid_part (c := fun y => pg D (T t) y) hm (hp t c ht (by omega))
  have h2 := bal100 hE (hA ((t + c) % 3) (Nat.mod_lt _ (by decide))).1
  have h3 := few1000 hK c1
  have hT := T_cases T D ht
  constructor
  · refine part_small _ badY (fun v => pg D (T t) v = (t + c) % 3) (fun v => Cyc (D.a (T t)) (D.b (W c)) (D.b v)) (fun v hv => ?_) hm'.2 h2 h3
    rcases classB F L ht (v := v) (c := c) (by rw [hv.1]; omega) with k | k
    · exact Or.inl k
    · refine Or.inr ⟨k, ?_⟩
      have cb := secB_cases L v
      obtain ⟨p0, p1, p2, p3, p4, p5⟩ := L
      obtain ⟨hv1, hv2⟩ := hv
      unfold Cyc
      rcases hc with rfl | rfl <;> omega
  · refine part_small _ badY (fun v => pg D (T t) v = (t + c) % 3) (fun v => Cyc (D.a (T t)) (D.b v) (D.b (W c))) (fun v hv => ?_) hm'.1 h2 h3
    rcases classB F L ht (v := v) (c := c) (by rw [hv.1]; omega) with k | k
    · exact Or.inl k
    · refine Or.inr ⟨k, ?_⟩
      have cb := secB_cases L v
      obtain ⟨p0, p1, p2, p3, p4, p5⟩ := L
      obtain ⟨hv1, hv2⟩ := hv
      unfold Cyc
      rcases hc with rfl | rfl <;> omega
theorem endB (hm : MidB D (T t) (W 0)) : 10 * cn (fun v => secB D T v = 0) ≤ 9 * b ∧ 10 * cn (fun v => secB D T v = 6) ≤ 9 * b := by
  have hm' := mid_part (c := fun y => pg D (T t) y) hm (hp t 0 ht (by omega))
  have h2 := bal100 hE (hA ((t + 0) % 3) (Nat.mod_lt _ (by decide))).1
  have h3 := few1000 hK c1
  have hT := T_cases T D ht
  constructor
  · refine part_small _ badY (fun v => pg D (T t) v = (t + 0) % 3) (fun v => Cyc (D.a (T t)) (D.b v) (D.b (W 0))) (fun v hv => ?_) hm'.1 h2 h3
    rcases classB F L ht (v := v) (c := 0) (by rw [hv]) with k | k
    · exact Or.inl k
    · refine Or.inr ⟨k, ?_⟩
      have cb := secB_cases L v
      obtain ⟨p0, p1, p2, p3, p4, p5⟩ := L
      unfold Cyc
      omega
  · refine part_small _ badY (fun v => pg D (T t) v = (t + 0) % 3) (fun v => Cyc (D.a (T t)) (D.b (W 0)) (D.b v)) (fun v hv => ?_) hm'.2 h2 h3
    rcases classB F L ht (v := v) (c := 0) (by rw [hv]) with k | k
    · exact Or.inl k
    · refine Or.inr ⟨k, ?_⟩
      have cb := secB_cases L v
      obtain ⟨p0, p1, p2, p3, p4, p5⟩ := L
      unfold Cyc
      omega
end

theorem near_of_frame {L E K t : Nat} (F : Frame D T W bad badY) (ht : t < 3) (hb : 0 < b) (hE : 100 + 2 * L ≤ E) (hK : 1000 + 9 * L ≤ K) (hA : BalA D E (T t)) (hB : BalB D E (W 0)) (mA : ∀ i, MidA D (W 0) (T i)) (mB : ∀ j, MidB D (T t) (W j))
    (c1 : K * cn badY ≤ 3 * b) (c2 : K * (sumFin (3 * a) fun x => cn (bad x)) ≤ 3 * a * (3 * b)) (c3 : ∀ x y, badY y → bad x y) : NearGlobal L a b D (secB D T) (secA D W) := by
  have hy : ∃ y, ¬ badY y := by
    have h : cn badY < cn fun _ : Fin (3 * b) => True := by
      rw [cn_true]
      have := few1000 (by omega : 1000 ≤ K) c1
      omega
    obtain ⟨y, -, hy⟩ := cn_exists_not h
    exact ⟨y, hy⟩
  obtain ⟨Ln, hp⟩ := line_of F hy
  have cX := few_badX F Ln hb c2 c3
  have cb := secB_cases Ln
  have ca := secA_cases Ln
  have low := fun c (hc : c < 3) => lowA Ln (by omega : 100 ≤ E) (by omega : 1000 ≤ K) hp hB cX hc (mA c)
  have lb1 := lowB F Ln ht (by omega : 100 ≤ E) (by omega : 1000 ≤ K) hp hA c1 (Or.inl rfl) (mB 1)
  have lb2 := lowB F Ln ht (by omega : 100 ≤ E) (by omega : 1000 ≤ K) hp hA c1 (Or.inr rfl) (mB 2)
  have lb0 := endB F Ln ht (by omega : 100 ≤ E) (by omega : 1000 ≤ K) hp hA c1 (mB 0)
  -- the sum of the exceptions
  have sum : ∀ Q : Fin (3 * b) → Fin (3 * a) → Prop, (∀ v s, Q v s → bad s v) → L * (sumFin (3 * b) fun v => cn (Q v)) ≤ a * b := by
    intro Q hQ
    have h1 : (sumFin (3 * b) fun v => cn (Q v)) = sumFin (3 * a) fun s => cn fun v => Q v s := cn_comm Q
    have h2 := sum_le fun s : Fin (3 * a) => cn_mono fun v : Fin (3 * b) => hQ v s
    rw [← h1] at h2
    have h3 := Nat.le_trans (Nat.mul_le_mul_left K h2) c2
    have h4 := Nat.mul_le_mul_right (sumFin (3 * b) fun v => cn (Q v)) (by omega : 9 * L ≤ K)
    have e1 : 9 * L * (sumFin (3 * b) fun v => cn (Q v)) = 9 * (L * (sumFin (3 * b) fun v => cn (Q v))) := Nat.mul_assoc _ _ _
    have e2 : 3 * a * (3 * b) = 9 * (a * b) := by grind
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
    refine size_close _ (badX D W) (fun s => pg D s (W 0) = i) (fun s hs => ?_) (by omega : 2 * L ≤ E) (by omega : 6 * L ≤ K) (hB i hi).1 (hB i hi).2 cX
    have hs : secA D W s = 2 * pg D s (W 0) + 1 := Classical.byContradiction hs
    unfold ga; omega
  · rw [count_eq]
    refine size_close _ badY (fun v => pg D (T t) v = (t + j) % 3) (fun v hv => ?_) (by omega : 2 * L ≤ E) (by omega : 6 * L ≤ K) (hA _ (Nat.mod_lt _ (by decide))).1 (hA _ (Nat.mod_lt _ (by decide))).2 c1
    obtain ⟨g1, g2⟩ := goodY F Ln hv
    have := pg_lt D (T 0) v
    rw [g2 t ht]
    unfold gb; omega
  · simp only [count_eq]
    exact sum _ fun v s h => Classical.byContradiction fun k => h (goodB v s k).1
  · simp only [count_eq]
    exact sum _ fun v s h => Classical.byContradiction fun k => (goodB v s k).2 h
  · rw [count_eq]
    have go : ∀ R : Fin (3 * a) → Prop, 10 * cn R ≤ 9 * a → (∀ s, inv D (secB D T) (secA D W) v s → R s) → 10 * cn (fun s => inv D (secB D T) (secA D W) v s) ≤ 9 * a :=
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
    have go : ∀ R : Fin (3 * b) → Prop, 10 * cn R ≤ 9 * b → (∀ v, inv D (secB D T) (secA D W) v s → R v) → 10 * cn (fun v => inv D (secB D T) (secA D W) v s) ≤ 9 * b :=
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
/-- **Step 4a.** Every drawing with at most as many crossings as the construction is close to the normal drawing on the whole. -/
theorem exists_near_global (L : Nat) : ∃ N : Nat, ∀ a b : Nat, N ≤ a → N ≤ b → ∀ D : BookDrawing (3 * a) (3 * b) 3,
    crossings D ≤ (3 * a - 1) * (3 * a - 2) / 6 * ((3 * b - 1) * (3 * b - 2) / 6) →
    ∃ (D' : BookDrawing (3 * a) (3 * b) 3) (sb : Fin (3 * b) → Nat) (sa : Fin (3 * a) → Nat), crossings D' = crossings D ∧ NearGlobal L a b D' sb sa := by
  obtain ⟨N, hN⟩ := exists_frame (100 + 2 * L) (1000 + 9 * L) (by omega)
  refine ⟨N + 1, fun a b ha hb D hD => ?_⟩
  obtain ⟨D', T, W, t, bad, badY, e, F, ht, hA, hB, mA, mB, c1, c2, c3⟩ := hN (3 * a) (3 * b) (by omega) (by omega) D hD
  exact ⟨D', _, _, e, near_of_frame F ht (by omega) (Nat.le_refl _) (Nat.le_refl _) hA hB mA mB c1 c2 c3⟩
end BookCrossing.Stable
