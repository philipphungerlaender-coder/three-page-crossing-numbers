import BookCrossing.Near.Balance
import BookCrossing.Near.Names
import BookCrossing.Near.Fits
import BookCrossing.Near.Rot
/-!
# A frame of six vertices

Every good drawing has six vertices `T 0, T 1, T 2, W 0, W 1, W 2` in the standard position such that almost every pair of further vertices fits to them.
-/
namespace BookCrossing.Struct
open BookCrossing BookCrossing.Num BookCrossing.Flag BookCrossing.Stable

/-- three vertices and a further one -/
def ext {α : Type} (W : Nat → α) (y : α) : Nat → α := fun j => if j < 3 then W j else y
/-- one vertex exchanged -/
def put {α : Type} (T : Nat → α) (k : Nat) (x : α) : Nat → α := fun j => if j = k then x else T j

theorem std_congr {C C' : Cf} {q : Nat} (h : Std C q) (hx : ∀ i, i < 3 → C'.x i = C.x i) (hy : ∀ j, j < 4 → C'.y j = C.y j) (hc : ∀ i j, i < 3 → j < 4 → C'.c i j = C.c i j) : Std C' q := by
  have hz : ∀ l, l < 7 → zz C'.x C'.y l = zz C.x C.y l := by
    intro l hl
    unfold zz
    cases e : Nat.blt l 3
    · show C'.y (l - 3) = C.y (l - 3); exact hy _ (by omega)
    · show C'.x l = C.x l; exact hx _ (by rw [Nat.blt_eq] at e; exact e)
  refine ⟨h.hq, fun i j hi hj => ?_, fun i hi => ?_, fun b d e hb hd he n1 n2 n3 => ?_⟩
  · rw [hc i j hi (by omega)]; exact h.page i j hi hj
  · rw [hc i 3 hi (by decide)]; exact h.page3 i hi
  · rw [hz b hb, hz d hd, hz e he]; exact h.cyc b d e hb hd he n1 n2 n3

section
variable {m n : Nat} (D : BookDrawing m n 3)
theorem std_rotate (z : Nat) (hz : z < big D) {T : Nat → Fin m} {Y : Nat → Fin n} {q : Nat} (h : Std (pull D T Y) q) : Std (pull (rotate D z hz) T Y) q := by
  have e : ∀ l, zz (pull (rotate D z hz) T Y).x (pull (rotate D z hz) T Y).y l = turn (big D) z (zz (pull D T Y).x (pull D T Y).y l) := by
    intro l
    unfold zz
    cases Nat.blt l 3 <;> rfl
  have b : ∀ l, zz (pull D T Y).x (pull D T Y).y l < big D := by
    intro l
    unfold zz
    cases Nat.blt l 3
    · exact b_lt_big D _
    · exact a_lt_big D _
  refine ⟨h.hq, h.page, h.page3, fun u v w hu hv hw n1 n2 n3 => ?_⟩
  rw [e, e, e, turn_cyc hz (b u) (b v) (b w)]
  exact h.cyc u v w hu hv hw n1 n2 n3

theorem mid_congr {k : Nat} {f f' c c' : Fin k → Nat} {z z' : Nat} (hc : ∀ x x', c' x' = c' x ↔ c x' = c x) (hf : ∀ x x', Cyc z' (f' x) (f' x') ↔ Cyc z (f x) (f x')) {x : Fin k} (h : Mid f c z x) : Mid f' c' z' x := by
  unfold Mid at *
  have e1 : cn (fun x' => c' x' = c' x ∧ Cyc z' (f' x') (f' x)) = cn (fun x' => c x' = c x ∧ Cyc z (f x') (f x)) := cn_congr fun x' => and_congr (hc x x') (hf x' x)
  have e2 : cn (fun x' => c' x' = c' x ∧ Cyc z' (f' x) (f' x')) = cn (fun x' => c x' = c x ∧ Cyc z (f x) (f x')) := cn_congr fun x' => and_congr (hc x x') (hf x x')
  rw [e1, e2]; exact h
theorem midA_rotate (z : Nat) (hz : z < big D) {y : Fin n} {x : Fin m} (h : MidA D y x) : MidA (rotate D z hz) y x :=
  mid_congr (fun _ _ => Iff.rfl) (fun x x' => turn_cyc hz (b_lt_big D y) (a_lt_big D x) (a_lt_big D x')) h
theorem midB_rotate (z : Nat) (hz : z < big D) {x : Fin m} {y : Fin n} (h : MidB D x y) : MidB (rotate D z hz) x y :=
  mid_congr (fun _ _ => Iff.rfl) (fun y y' => turn_cyc hz (a_lt_big D x) (b_lt_big D y) (b_lt_big D y')) h
theorem midA_paged {p q : Nat} (hp : p < 3) (hq : q < 3) (hpq : p ≠ q) {y : Fin n} {x : Fin m} (h : MidA D y x) : MidA (paged D p q) y x :=
  mid_congr (fun x x' => rn_inj hp hq hpq (pg_lt D x' y) (pg_lt D x y)) (fun _ _ => Iff.rfl) h
theorem midB_paged {p q : Nat} (hp : p < 3) (hq : q < 3) (hpq : p ≠ q) {x : Fin m} {y : Fin n} (h : MidB D x y) : MidB (paged D p q) x y :=
  mid_congr (fun y y' => rn_inj hp hq hpq (pg_lt D x y') (pg_lt D x y)) (fun _ _ => Iff.rfl) h
/-- the old name of a page -/
theorem old_name' : ∀ p q c : Fin 3, p ≠ q → ∃ c' : Fin 3, ∀ e : Fin 3, (rn p.val q.val e.val = c.val ↔ e.val = c'.val) := by decide
theorem old_name (p : Nat) (hp : p < 3) (q : Nat) (hq : q < 3) (hpq : p ≠ q) (c : Nat) (hc : c < 3) : ∃ c', c' < 3 ∧ ∀ e, e < 3 → (rn p q e = c ↔ e = c') := by
  obtain ⟨c', h⟩ := old_name' ⟨p, hp⟩ ⟨q, hq⟩ ⟨c, hc⟩ fun h => hpq (Fin.ext_iff.1 h)
  exact ⟨c'.val, c'.isLt, fun e he => h ⟨e, he⟩⟩
theorem balA_paged {p q E : Nat} (hp : p < 3) (hq : q < 3) (hpq : p ≠ q) {x : Fin m} (h : BalA D E x) : BalA (paged D p q) E x := by
  intro c hc
  obtain ⟨c', hc', h1⟩ := old_name p hp q hq hpq c hc
  have e : cn (fun y => pg (paged D p q) x y = c) = cn fun y => pg D x y = c' := cn_congr fun y => h1 _ (pg_lt D x y)
  rw [e]; exact h c' hc'
theorem balB_paged {p q E : Nat} (hp : p < 3) (hq : q < 3) (hpq : p ≠ q) {y : Fin n} (h : BalB D E y) : BalB (paged D p q) E y := by
  intro c hc
  obtain ⟨c', hc', h1⟩ := old_name p hp q hq hpq c hc
  have e : cn (fun x => pg (paged D p q) x y = c) = cn fun x => pg D x y = c' := cn_congr fun x => h1 _ (pg_lt D x y)
  rw [e]; exact h c' hc'
end

/-- sorting three numbers -/
theorem sort3 (r : Nat → Nat) (h01 : r 0 ≠ r 1) (h02 : r 0 ≠ r 2) (h12 : r 1 ≠ r 2) : ∃ s0 s1 s2, P3 s0 s1 s2 ∧ r s0 < r s1 ∧ r s1 < r s2 := by
  have h : (r 0 < r 1 ∧ r 1 < r 2) ∨ (r 0 < r 2 ∧ r 2 < r 1) ∨ (r 1 < r 0 ∧ r 0 < r 2) ∨ (r 1 < r 2 ∧ r 2 < r 0) ∨ (r 2 < r 0 ∧ r 0 < r 1) ∨ (r 2 < r 1 ∧ r 1 < r 0) := by omega
  rcases h with h | h | h | h | h | h
  · exact ⟨0, 1, 2, by unfold P3; omega, h⟩
  · exact ⟨0, 2, 1, by unfold P3; omega, h⟩
  · exact ⟨1, 0, 2, by unfold P3; omega, h⟩
  · exact ⟨1, 2, 0, by unfold P3; omega, h⟩
  · exact ⟨2, 0, 1, by unfold P3; omega, h⟩
  · exact ⟨2, 1, 0, by unfold P3; omega, h⟩

/-- exchanging one of three vertices, with sorted names -/
theorem exchange {α : Type} (t0 t1 t2 x : α) {s0 s1 s2 k : Nat} (hs : P3 s0 s1 s2) (hk : k < 3) (Q : α → α → α → Prop) (h0 : Q x t1 t2) (h1 : Q t0 x t2) (h2 : Q t0 t1 x) :
    ∃ r0 r1 r2, Q r0 r1 r2 ∧ ∀ j, j < 3 → e3 r0 r1 r2 (e3 s0 s1 s2 j) = put (fun j => e3 t0 t1 t2 (e3 s0 s1 s2 j)) k x j := by
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  have lt3 : ∀ {P : Nat → Prop}, P 0 → P 1 → P 2 → ∀ j, j < 3 → P j := by
    intro P p0 p1 p2 j hj
    have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases this with rfl | rfl | rfl <;> assumption
  rcases P3_cases hs with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> rcases hk' with rfl | rfl | rfl <;>
    first
    | exact ⟨x, t1, t2, h0, lt3 rfl rfl rfl⟩
    | exact ⟨t0, x, t2, h1, lt3 rfl rfl rfl⟩
    | exact ⟨t0, t1, x, h2, lt3 rfl rfl rfl⟩

/-- The six vertices fit to `y`, or to `x` and `y`, apart from exceptions. -/
structure Frame {m n : Nat} (D : BookDrawing m n 3) (T : Nat → Fin m) (W : Nat → Fin n) (bad : Fin m → Fin n → Prop) (badY : Fin n → Prop) : Prop where
  b0 : D.b (W 0) = 0
  tupY : ∀ y, ¬ badY y → Std (pull D T (ext W y)) (pg D (T 0) y)
  tupX : ∀ x y, ¬ bad x y → Std (pull D (put T (pg D x (W 0)) x) (ext W y)) (pg D (put T (pg D x (W 0)) x 0) y)

section
variable {m n : Nat} (D : BookDrawing m n 3)
/-- the exceptions -/
def exY (t0 t1 t2 : Fin m) (w0 w1 w2 y : Fin n) : Prop := Odd (pull D (e3 t0 t1 t2) (e4 w0 w1 w2 y))
def exX (t0 t1 t2 : Fin m) (w0 w1 w2 : Fin n) (x : Fin m) (y : Fin n) : Prop := (exY D x t1 t2 w0 w1 w2 y ∨ exY D t0 x t2 w0 w1 w2 y) ∨ (exY D t0 t1 x w0 w1 w2 y ∨ exY D t0 t1 t2 w0 w1 w2 y)

theorem lt3 {P : Nat → Prop} (p0 : P 0) (p1 : P 1) (p2 : P 2) : ∀ j, j < 3 → P j := by
  intro j hj
  have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases this with rfl | rfl | rfl <;> assumption
theorem lt4 {P : Nat → Prop} (p0 : P 0) (p1 : P 1) (p2 : P 2) (p3 : P 3) : ∀ j, j < 4 → P j := by
  intro j hj
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> assumption
theorem normalC_congr {C C' : Cf} (hx : ∀ i, i < 3 → C'.x i = C.x i) (hy : ∀ j, j < 4 → C'.y j = C.y j) (hc : ∀ i j, i < 3 → j < 4 → C'.c i j = C.c i j) : NormalC C' = NormalC C := by
  unfold NormalC
  have e1 : (fun s : Fin 3 => C'.x s.val) = fun s => C.x s.val := funext fun s => hx _ s.isLt
  have e2 : (fun s : Fin 4 => C'.y s.val) = fun s => C.y s.val := funext fun s => hy _ s.isLt
  have e3 : (fun (s : Fin 3) (t : Fin 4) => C'.c s.val t.val) = fun s t => C.c s.val t.val := funext fun s => funext fun t => hc _ _ s.isLt t.isLt
  rw [e1, e2, e3]
theorem rn_names : ∀ p q e : Fin 3, p ≠ q → rn p.val q.val p.val = 0 ∧ rn p.val q.val q.val = 1 ∧ (e ≠ p → e ≠ q → rn p.val q.val e.val = 2) := by decide

theorem frame_of (t0 t1 t2 : Fin m) (w0 w1 w2 : Fin n) (h1 : pg D t1 w0 = (pg D t0 w0 + 1) % 3) (h2 : pg D t2 w0 = (pg D t0 w0 + 2) % 3) (h3 : pg D t0 w1 = (pg D t0 w0 + 1) % 3) (h4 : pg D t0 w2 = (pg D t0 w0 + 2) % 3) :
    ∃ p q s0 s1 s2 u1 u2, p < 3 ∧ q < 3 ∧ p ≠ q ∧ P3 s0 s1 s2 ∧ (u1 = 1 ∧ u2 = 2 ∨ u1 = 2 ∧ u2 = 1) ∧
      Frame (rotate (paged D p q) (D.b w0) (b_lt_big (paged D p q) w0)) (fun i => e3 t0 t1 t2 (e3 s0 s1 s2 i)) (fun j => e3 w0 w1 w2 (e3 0 u1 u2 j)) (exX D t0 t1 t2 w0 w1 w2) (exY D t0 t1 t2 w0 w1 w2) := by
  have l0 := pg_lt D t0 w0
  -- sort the vertices of the first part
  have ne : ∀ {x x' : Fin m}, pg D x w0 ≠ pg D x' w0 → turn (big D) (D.b w0) (D.a x) ≠ turn (big D) (D.b w0) (D.a x') := by
    intro x x' h e
    exact h (by rw [D.a_inj _ _ (turn_inj (b_lt_big D w0) (a_lt_big D x) (a_lt_big D x') e)])
  obtain ⟨s0, s1, s2, hs, r1, r2⟩ := sort3 (fun i => turn (big D) (D.b w0) (D.a (e3 t0 t1 t2 i))) (ne (x := t0) (x' := t1) (by omega)) (ne (x := t0) (x' := t2) (by omega)) (ne (x := t1) (x' := t2) (by omega))
  have k1 : Cyc (D.b w0) (D.a (e3 t0 t1 t2 s0)) (D.a (e3 t0 t1 t2 s1)) := (turn_lt_iff (b_lt_big D w0) (a_lt_big D _) (a_lt_big D _) (D.ab _ _)).1 r1
  have k2 : Cyc (D.b w0) (D.a (e3 t0 t1 t2 s1)) (D.a (e3 t0 t1 t2 s2)) := (turn_lt_iff (b_lt_big D w0) (a_lt_big D _) (a_lt_big D _) (D.ab _ _)).1 r2
  -- sort the vertices of the second part
  have nb : ∀ {y y' : Fin n}, pg D t0 y ≠ pg D t0 y' → D.b y ≠ D.b y' := fun h e => h (by rw [D.b_inj _ _ e])
  have hu : ∃ u1 u2, (u1 = 1 ∧ u2 = 2 ∨ u1 = 2 ∧ u2 = 1) ∧ Cyc (D.b w0) (D.b (e3 w0 w1 w2 u1)) (D.b (e3 w0 w1 w2 u2)) := by
    rcases Struct.cyc_or (nb (y := w0) (y' := w1) (by omega)) (nb (y := w1) (y' := w2) (by omega)) (nb (y := w0) (y' := w2) (by omega)) with h | h
    · exact ⟨1, 2, Or.inl ⟨rfl, rfl⟩, h⟩
    · exact ⟨2, 1, Or.inr ⟨rfl, rfl⟩, h⟩
  obtain ⟨u1, u2, hu, k3⟩ := hu
  -- the names of the pages
  have hp := pg_lt D (e3 t0 t1 t2 s0) w0
  have hq := pg_lt D (e3 t0 t1 t2 s1) w0
  have hr := pg_lt D (e3 t0 t1 t2 s2) w0
  have hne : pg D (e3 t0 t1 t2 s0) w0 ≠ pg D (e3 t0 t1 t2 s1) w0 ∧ pg D (e3 t0 t1 t2 s2) w0 ≠ pg D (e3 t0 t1 t2 s0) w0 ∧ pg D (e3 t0 t1 t2 s2) w0 ≠ pg D (e3 t0 t1 t2 s1) w0 := by
    have a0 : pg D (e3 t0 t1 t2 0) w0 = pg D t0 w0 := rfl
    have a1 : pg D (e3 t0 t1 t2 1) w0 = pg D t1 w0 := rfl
    have a2 : pg D (e3 t0 t1 t2 2) w0 = pg D t2 w0 := rfl
    rcases P3_cases hs with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega
  refine ⟨pg D (e3 t0 t1 t2 s0) w0, pg D (e3 t0 t1 t2 s1) w0, s0, s1, s2, u1, u2, hp, hq, hne.1, hs, hu, ?_⟩
  have hnames := rn_names ⟨_, hp⟩ ⟨_, hq⟩ ⟨_, hr⟩ fun h => hne.1 (Fin.ext_iff.1 h)
  obtain ⟨n0, n1, n2⟩ := hnames
  have n0 : rn (pg D (e3 t0 t1 t2 s0) w0) (pg D (e3 t0 t1 t2 s1) w0) (pg D (e3 t0 t1 t2 s0) w0) = 0 := n0
  have n1 : rn (pg D (e3 t0 t1 t2 s0) w0) (pg D (e3 t0 t1 t2 s1) w0) (pg D (e3 t0 t1 t2 s1) w0) = 1 := n1
  have n2 : rn (pg D (e3 t0 t1 t2 s0) w0) (pg D (e3 t0 t1 t2 s1) w0) (pg D (e3 t0 t1 t2 s2) w0) = 2 := n2 (fun h => hne.2.1 (Fin.ext_iff.1 h)) (fun h => hne.2.2 (Fin.ext_iff.1 h))
  have inj := @rn_inj _ _ hp hq hne.1
  generalize ep : pg D (e3 t0 t1 t2 s0) w0 = p at *
  generalize eq : pg D (e3 t0 t1 t2 s1) w0 = q at *
  -- a normal tuple with sorted names
  have hP4 : P4 0 u1 u2 3 := by unfold P4; omega
  let T := fun i => e3 t0 t1 t2 (e3 s0 s1 s2 i)
  let W := fun j => e3 w0 w1 w2 (e3 0 u1 u2 j)
  have hY : ∀ y, ∀ j, j < 4 → e4 w0 w1 w2 y (e4 0 u1 u2 3 j) = ext W y j := by
    intro y
    rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact lt4 rfl rfl rfl rfl
  have tup : ∀ {r0 r1 r2 : Fin m} {y : Fin n}, ¬ exY D r0 r1 r2 w0 w1 w2 y → ∀ T' : Nat → Fin m, (∀ i, i < 3 → e3 r0 r1 r2 (e3 s0 s1 s2 i) = T' i) → NormalC (pull (paged D p q) T' (ext W y)) = true := by
    intro r0 r1 r2 y h T' hT
    rw [← not_odd h hp hq hne.1 hs hP4]
    refine normalC_congr (fun i hi => ?_) (fun j hj => ?_) fun i j hi hj => ?_
    · show D.a (T' i) = D.a (e3 r0 r1 r2 (e3 s0 s1 s2 i)); rw [hT i hi]
    · show D.b (ext W y j) = D.b (e4 w0 w1 w2 y (e4 0 u1 u2 3 j)); rw [hY y j hj]
    · show rn p q (D.page (T' i) (ext W y j)).val = rn p q (D.page (e3 r0 r1 r2 (e3 s0 s1 s2 i)) (e4 w0 w1 w2 y (e4 0 u1 u2 3 j))).val; rw [hT i hi, hY y j hj]
  have n0' : rn p q (pg D (e3 t0 t1 t2 s0) w0) = 0 := by rw [ep]; exact n0
  have n1' : rn p q (pg D (e3 t0 t1 t2 s1) w0) = 1 := by rw [eq]; exact n1
  have hN : ∀ i, i < 3 → rn p q (pg D (T i) w0) = i := lt3 n0' n1' n2
  have stdY : ∀ y, ¬ exY D t0 t1 t2 w0 w1 w2 y → Std (pull (paged D p q) T (ext W y)) (pg (paged D p q) (T 0) y) := by
    intro y h
    have hC := tup h T fun _ _ => rfl
    obtain ⟨-, hadd, -⟩ := (normal_iff _).1 hC
    have hg := pull_good (paged D p q) T (ext W y)
    -- the pages at `t0`
    obtain ⟨i0, hi0, e0⟩ : ∃ i0, i0 < 3 ∧ T i0 = t0 := by
      show ∃ i0, i0 < 3 ∧ e3 t0 t1 t2 (e3 s0 s1 s2 i0) = t0
      rcases P3_cases hs with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact ⟨0, by decide, rfl⟩ | exact ⟨1, by decide, rfl⟩ | exact ⟨2, by decide, rfl⟩
    have a1 := hadd i0 1 hi0 (by decide)
    have a2 := hadd i0 2 hi0 (by decide)
    have c0 : (pull (paged D p q) T (ext W y)).c 0 0 = 0 := hN 0 (by decide)
    have c1 : (pull (paged D p q) T (ext W y)).c i0 0 = rn p q (pg D t0 w0) := by rw [← e0]; rfl
    have c2 : (pull (paged D p q) T (ext W y)).c i0 1 = rn p q (pg D t0 (W 1)) := by rw [← e0]; rfl
    have c3 : (pull (paged D p q) T (ext W y)).c i0 2 = rn p q (pg D t0 (W 2)) := by rw [← e0]; rfl
    have d1 := hg.1 0 1
    have d2 := hg.1 0 2
    have d3 := hg.1 i0 0
    have d4 := hg.1 i0 1
    have d5 := hg.1 i0 2
    have hW : pg D t0 (W 1) ≠ pg D t0 w0 ∧ pg D t0 (W 2) ≠ pg D t0 w0 ∧ pg D t0 (W 1) ≠ pg D t0 (W 2) := by
      show pg D t0 (e3 w0 w1 w2 u1) ≠ _ ∧ pg D t0 (e3 w0 w1 w2 u2) ≠ _ ∧ pg D t0 (e3 w0 w1 w2 u1) ≠ pg D t0 (e3 w0 w1 w2 u2)
      have b1 : pg D t0 (e3 w0 w1 w2 1) = pg D t0 w1 := rfl
      have b2 : pg D t0 (e3 w0 w1 w2 2) = pg D t0 w2 := rfl
      rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have f1 : rn p q (pg D t0 (W 1)) ≠ rn p q (pg D t0 w0) := fun h => hW.1 ((inj (pg_lt D _ _) (pg_lt D _ _)).1 h)
    have f2 : rn p q (pg D t0 (W 2)) ≠ rn p q (pg D t0 w0) := fun h => hW.2.1 ((inj (pg_lt D _ _) (pg_lt D _ _)).1 h)
    have f3 : rn p q (pg D t0 (W 1)) ≠ rn p q (pg D t0 (W 2)) := fun h => hW.2.2 ((inj (pg_lt D _ _) (pg_lt D _ _)).1 h)
    rw [← c1, ← c2] at f1
    rw [← c1, ← c3] at f2
    rw [← c2, ← c3] at f3
    exact std_of_sorted hg hC hN (by omega) (by omega) (by omega) k1 k2 k3
  refine ⟨turn_self _ _, fun y h => std_rotate _ _ _ (stdY y h), fun x y h => std_rotate _ _ _ ?_⟩
  have hx1 : ¬ exY D x t1 t2 w0 w1 w2 y := fun k => h (Or.inl (Or.inl k))
  have hx2 : ¬ exY D t0 x t2 w0 w1 w2 y := fun k => h (Or.inl (Or.inr k))
  have hx3 : ¬ exY D t0 t1 x w0 w1 w2 y := fun k => h (Or.inr (Or.inl k))
  have F := stdY y fun k => h (Or.inr (Or.inr k))
  let k := rn p q (pg D x w0)
  have hk : k < 3 := rn_lt p q _
  obtain ⟨r0, r1, r2, hQ, hr⟩ := exchange t0 t1 t2 x hs hk (fun r0 r1 r2 => ¬ exY D r0 r1 r2 w0 w1 w2 y) hx1 hx2 hx3
  have hC := tup hQ (put T k x) hr
  have hT : ∀ i, i ≠ k → put T k x i = T i := fun i hi => by unfold put; simp [hi]
  have hT' : put T k x k = x := by unfold put; simp
  show Std (pull (paged D p q) (put T k x) (ext W y)) (pg (paged D p q) (put T k x 0) y)
  let r := if k = 0 then 1 else 0
  have hrk : r < 2 ∧ r ≠ k := by
    show (if k = 0 then 1 else 0) < 2 ∧ (if k = 0 then 1 else 0) ≠ k
    split <;> omega
  refine std_of_anchor (r := r) (pull_good _ _ _) hC (fun i hi => ?_) (by omega) ?_ ?_ ?_ ?_
  · show rn p q (pg D (put T k x i) w0) = i
    by_cases e : i = k
    · rw [e, hT']
    · rw [hT i e]; exact hN i hi
  · show pg (paged D p q) (put T k x r) (W 1) = _
    rw [hT r hrk.2]; exact F.page r 1 (by omega) (by decide)
  · show pg (paged D p q) (put T k x r) (W 2) = _
    rw [hT r hrk.2]; exact F.page r 2 (by omega) (by decide)
  · exact k3
  · show Cyc (D.b (ext W y r)) (D.a (put T k x r)) (D.b (ext W y ((r + 1) % 3)))
    rw [hT r hrk.2]
    have hr' : r = 0 ∨ r = 1 := by omega
    rcases hr' with hr' | hr' <;> rw [hr']
    · exact (F.cyc 3 0 4 (by decide) (by decide) (by decide) (by simp [sl]) (by simp [sl]) (by simp [sl])).2 (by unfold Cyc sl; simp)
    · exact (F.cyc 4 1 5 (by decide) (by decide) (by decide) (by simp [sl]) (by simp [sl]) (by simp [sl])).2 (by unfold Cyc sl; simp)

theorem few_exX (t0 t1 t2 : Fin m) (w0 w1 w2 : Fin n) : (sumFin m fun x => cn (exX D t0 t1 t2 w0 w1 w2 x)) ≤ phi D t0 w0 t1 t2 w1 w2 := by
  have h : ∀ x, cn (exX D t0 t1 t2 w0 w1 w2 x) ≤ od D x t1 t2 w0 w1 w2 + od D t0 x t2 w0 w1 w2 + od D t0 t1 x w0 w1 w2 + od D t0 t1 t2 w0 w1 w2 := by
    intro x
    have a1 := cn_or (fun y => exY D x t1 t2 w0 w1 w2 y ∨ exY D t0 x t2 w0 w1 w2 y) (fun y => exY D t0 t1 x w0 w1 w2 y ∨ exY D t0 t1 t2 w0 w1 w2 y)
    have a2 := cn_or (exY D x t1 t2 w0 w1 w2) (exY D t0 x t2 w0 w1 w2)
    have a3 := cn_or (exY D t0 t1 x w0 w1 w2) (exY D t0 t1 t2 w0 w1 w2)
    show cn (fun y => (exY D x t1 t2 w0 w1 w2 y ∨ exY D t0 x t2 w0 w1 w2 y) ∨ (exY D t0 t1 x w0 w1 w2 y ∨ exY D t0 t1 t2 w0 w1 w2 y)) ≤ cn (exY D x t1 t2 w0 w1 w2) + cn (exY D t0 x t2 w0 w1 w2) + cn (exY D t0 t1 x w0 w1 w2) + cn (exY D t0 t1 t2 w0 w1 w2)
    omega
  have h1 := sum_le h
  rw [sumFin_add, sumFin_add, sumFin_add, sum_const] at h1
  exact h1
end

theorem phi_small {m n K S P : Nat} (hm : 0 < m) (hn : 0 < n) (h1 : n * (n * (m * (m * (n * (m * P))))) ≤ 18750 * (4 * (m * S))) (h2 : 75000 * K * S ≤ m * m * m * (n * n * n * n)) : K * P ≤ m * n := by
  have h3 := Nat.mul_le_mul_left K h1
  have h4 := Nat.mul_le_mul_left m h2
  have e1 : K * (n * (n * (m * (m * (n * (m * P)))))) = n * n * n * (m * m * m) * (K * P) := by grind
  have e2 : K * (18750 * (4 * (m * S))) = m * (75000 * K * S) := by grind
  have e3 : m * (m * m * m * (n * n * n * n)) = n * n * n * (m * m * m) * (m * n) := by grind
  rw [e1, e2] at h3
  rw [e3] at h4
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans h3 h4) (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hn hn) hn) (Nat.mul_pos (Nat.mul_pos hm hm) hm))

/-- the frame with all its properties -/
theorem exists_frame (E K : Nat) (hE : 100 ≤ E) : ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → ∀ D : BookDrawing m n 3, crossings D ≤ U m n →
    ∃ (D' : BookDrawing m n 3) (T : Nat → Fin m) (W : Nat → Fin n) (t : Nat) (bad : Fin m → Fin n → Prop) (badY : Fin n → Prop), crossings D' = crossings D ∧ Frame D' T W bad badY ∧ t < 3 ∧
      BalA D' E (T t) ∧ BalB D' E (W 0) ∧ (∀ i, MidA D' (W 0) (T i)) ∧ (∀ j, MidB D' (T t) (W j)) ∧ K * cn badY ≤ n ∧ K * (sumFin m fun x => cn (bad x)) ≤ m * n ∧ ∀ x y, badY y → bad x y := by
  obtain ⟨N1, h1⟩ := few_odd (75000 * K)
  obtain ⟨N2, h2⟩ := few_unbalanced E
  refine ⟨N1 + N2 + 1000, fun m n hm hn D hD => ?_⟩
  obtain ⟨hA, hB⟩ := h2 m n (by omega) (by omega) D hD
  obtain ⟨t0, w0, t1, t2, w1, w2, hp, a1, a2, b1, b2, hs⟩ := select D hE (by omega) (by omega) hA hB (phi D)
  rw [sum_phi] at hs
  have hphi := phi_small (by omega) (by omega) hs (h1 m n (by omega) (by omega) D hD)
  obtain ⟨p, q, s0, s1, s2, u1, u2, hp3, hq3, hpq, hS, hu, F⟩ := frame_of D t0 t1 t2 w0 w1 w2 a1.1 a2.1 b1.1 b2.1
  have hz := b_lt_big (paged D p q) w0
  obtain ⟨i0, hi0, e0⟩ : ∃ i0, i0 < 3 ∧ e3 t0 t1 t2 (e3 s0 s1 s2 i0) = t0 := by
    rcases P3_cases hS with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact ⟨0, by decide, rfl⟩ | exact ⟨1, by decide, rfl⟩ | exact ⟨2, by decide, rfl⟩
  have hle := few_exX D t0 t1 t2 w0 w1 w2
  have mA : ∀ i, MidA D w0 (e3 t0 t1 t2 i) := by
    intro i
    match i with
    | 0 => exact hp.2.2.1
    | 1 => exact a1.2
    | _ + 2 => exact a2.2
  have mB : ∀ j, MidB D t0 (e3 w0 w1 w2 j) := by
    intro j
    match j with
    | 0 => exact hp.2.2.2
    | 1 => exact b1.2
    | _ + 2 => exact b2.2
  refine ⟨_, _, _, i0, _, _, ?_, F, hi0, ?_, ?_, fun i => ?_, fun j => ?_, ?_, ?_, fun x y h => Or.inr (Or.inr h)⟩
  · exact (crossings_rotate (paged D p q) _ hz).trans (crossings_paged D hp3 hq3 hpq)
  · show BalA (rotate (paged D p q) (D.b w0) hz) E (e3 t0 t1 t2 (e3 s0 s1 s2 i0))
    rw [e0]; exact balA_paged D hp3 hq3 hpq hp.1
  · exact balB_paged D hp3 hq3 hpq hp.2.1
  · exact midA_rotate (paged D p q) _ hz (midA_paged D hp3 hq3 hpq (mA _))
  · show MidB (rotate (paged D p q) (D.b w0) hz) (e3 t0 t1 t2 (e3 s0 s1 s2 i0)) _
    rw [e0]; exact midB_rotate (paged D p q) _ hz (midB_paged D hp3 hq3 hpq (mB _))
  · have k1 : m * cn (exY D t0 t1 t2 w0 w1 w2) ≤ phi D t0 w0 t1 t2 w1 w2 := Nat.le_add_left _ _
    have k2 := Nat.le_trans (Nat.mul_le_mul_left K k1) hphi
    have k3 : K * (m * cn (exY D t0 t1 t2 w0 w1 w2)) = m * (K * cn (exY D t0 t1 t2 w0 w1 w2)) := by grind
    rw [k3] at k2
    exact Nat.le_of_mul_le_mul_left k2 (by omega)
  · exact Nat.le_trans (Nat.mul_le_mul_left K hle) hphi
end BookCrossing.Struct
