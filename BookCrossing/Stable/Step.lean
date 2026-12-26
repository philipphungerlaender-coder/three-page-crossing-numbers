import BookCrossing.Stable.Pattern
/-!
# Patterns with numbers

`cpat k I` is the pattern with the cyclic order number `k` and the pages that are the digits of `I` in base 3.
A witness for a pattern describes how two copies of one of its vertices give a pattern that is known to be rare.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

def can (k : Nat) : Nat → Nat := zz (ent (wa k)) (ent (wb k))
/-- digit number `e` of `I` in base 3 -/
def up (I e : Nat) : Nat := Nat.mod (Nat.div I (Nat.pow 3 e)) 3
def cpat (k I : Nat) : Cf → Prop := Pat (can k) fun a b => up I (ed a b)
def perms3 : List (List Nat) := [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]]
def pairs : List (List Nat) := [[0, 1], [0, 2], [1, 0], [1, 2], [2, 0], [2, 1]]
def pl3 (L : List Nat) : Nat → Nat := e3 (ent L 0) (ent L 1) (ent L 2)
def pl4 (L : List Nat) : Nat → Nat := e4 (ent L 0) (ent L 1) (ent L 2) (ent L 3)
/-- other names for the vertices -/
def lab (s t : Nat → Nat) (u : Nat) : Nat := bif Nat.blt u 3 then s u else Nat.add (t (Nat.sub u 3)) 3
/-- endpoints of the edge number `e` -/
def eaL : List Nat := [0, 2, 1, 1, 2, 0, 1, 2, 0, 0, 1, 2]
def ebL : List Nat := [3, 2, 1, 0, 0, 2, 3, 1, 0, 1, 2, 3]
/-- the number with the digits `g 0, …, g 11` in base 3 -/
def pk12 (g : Nat → Nat) : Nat :=
  Nat.add (g 0) (Nat.mul 3 (Nat.add (g 1) (Nat.mul 3 (Nat.add (g 2) (Nat.mul 3 (Nat.add (g 3) (Nat.mul 3 (Nat.add (g 4) (Nat.mul 3 (Nat.add (g 5) (Nat.mul 3
    (Nat.add (g 6) (Nat.mul 3 (Nat.add (g 7) (Nat.mul 3 (Nat.add (g 8) (Nat.mul 3 (Nat.add (g 9) (Nat.mul 3 (Nat.add (g 10) (Nat.mul 3 (g 11))))))))))))))))))))))
theorem up_pk12 (g : Nat → Nat) (h : ∀ e, g e < 3) {e : Nat} (he : e < 12) : up (pk12 g) e = g e := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4; have h5 := h 5
  have h6 := h 6; have h7 := h 7; have h8 := h 8; have h9 := h 9; have h10 := h 10; have h11 := h 11
  show (g 0 + 3 * (g 1 + 3 * (g 2 + 3 * (g 3 + 3 * (g 4 + 3 * (g 5 + 3 * (g 6 + 3 * (g 7 + 3 * (g 8 + 3 * (g 9 + 3 * (g 10 + 3 * g 11))))))))))) / 3 ^ e % 3 = g e
  have : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 ∨ e = 6 ∨ e = 7 ∨ e = 8 ∨ e = 9 ∨ e = 10 ∨ e = 11 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
theorem up_lt (I e : Nat) : up I e < 3 := Nat.mod_lt _ (by decide)
theorem ed_spec {a b : Nat} (ha : a < 3) (hb : b < 4) : ed a b < 12 ∧ ent eaL (ed a b) = a ∧ ent ebL (ed a b) = b := by
  have h : ∀ a, a < 3 → ∀ b, b < 4 → ed a b < 12 ∧ ent eaL (ed a b) = a ∧ ent ebL (ed a b) = b := by decide +kernel
  exact h a ha b hb

/-- the pattern `Q, F` is the pattern of some number with property `known`, up to the names of vertices and pages -/
def fit (known : Nat → Nat → Bool) (Q : Nat → Nat) (F : Nat → Nat → Nat) (s t : Nat → Nat) (r k p q : Nat) : Bool :=
  (seven.all fun u => Nat.beq (rk [Q 0, Q 1, Q 2, Q 3, Q 4, Q 5, Q 6] (Q (lab s t u))) (rot r (can k u))) &&
    known k (pk12 fun e => rn p q (F (s (ent eaL e)) (t (ent ebL e))))
theorem lab_lt {s0 s1 s2 t0 t1 t2 t3 : Nat} (hs : P3 s0 s1 s2) (ht : P4 t0 t1 t2 t3) (u : Nat) : lab (e3 s0 s1 s2) (e4 t0 t1 t2 t3) u < 7 := by
  have a : ∀ v, e3 s0 s1 s2 v < 3 := by
    intro v
    match v with
    | 0 => exact hs.1
    | 1 => exact hs.2.1
    | _ + 2 => exact hs.2.2.1
  have b : ∀ v, e4 t0 t1 t2 t3 v < 4 := by
    intro v
    match v with
    | 0 => exact ht.1
    | 1 => exact ht.2.1
    | 2 => exact ht.2.2.1
    | _ + 3 => exact ht.2.2.2.1
  unfold lab
  cases Nat.blt u 3
  · have := b (Nat.sub u 3)
    show e4 t0 t1 t2 t3 (Nat.sub u 3) + 3 < 7
    omega
  · have := a u
    show e3 s0 s1 s2 u < 7
    omega
theorem e3_lt {s0 s1 s2 : Nat} (hs : P3 s0 s1 s2) (v : Nat) : e3 s0 s1 s2 v < 3 := by
  match v with
  | 0 => exact hs.1
  | 1 => exact hs.2.1
  | _ + 2 => exact hs.2.2.1
theorem e4_lt {t0 t1 t2 t3 : Nat} (ht : P4 t0 t1 t2 t3) (v : Nat) : e4 t0 t1 t2 t3 v < 4 := by
  match v with
  | 0 => exact ht.1
  | 1 => exact ht.2.1
  | 2 => exact ht.2.2.1
  | _ + 3 => exact ht.2.2.2.1
theorem zz_re {s0 s1 s2 t0 t1 t2 t3 : Nat} (hs : P3 s0 s1 s2) (x y : Nat → Nat) (u : Nat) :
    zz (fun a => x (e3 s0 s1 s2 a)) (fun b => y (e4 t0 t1 t2 t3 b)) u = zz x y (lab (e3 s0 s1 s2) (e4 t0 t1 t2 t3) u) := by
  unfold zz lab
  cases Nat.blt u 3
  · have h : Nat.blt (Nat.add (e4 t0 t1 t2 t3 (Nat.sub u 3)) 3) 3 = false := by
      rw [blt_eq]; exact decide_eq_false (by show ¬ _ + 3 < 3; omega)
    simp only [Bool.cond_false, h]
    rfl
  · have h : Nat.blt (e3 s0 s1 s2 u) 3 = true := Nat.ble_eq_true_of_le (e3_lt hs u)
    simp only [Bool.cond_true, h]
theorem can_lt {k u : Nat} (hk : k < 5) (hu : u < 7) : can k u < 7 := by
  have h : ∀ k, k < 5 → ∀ u, u < 7 → can k u < 7 := by decide +kernel
  exact h k hk u hu
theorem can_inj {k : Nat} (hk : k < 5) : Inj7 (can k) := by
  have h : ∀ k, k < 5 → ∀ u, u < 7 → ∀ v, v < 7 → u ≠ v → can k u ≠ can k v := by decide +kernel
  exact fun u v hu hv => h k hk u hu v hv

theorem fit_rare {known : Nat → Nat → Bool} {Q : Nat → Nat} {F : Nat → Nat → Nat} {s0 s1 s2 t0 t1 t2 t3 r k p q : Nat} (hs : P3 s0 s1 s2) (ht : P4 t0 t1 t2 t3) (hr : r < 7) (hk : k < 5)
    (hp : p < 3) (hq : q < 3) (hpq : p ≠ q) (h : fit known Q F (e3 s0 s1 s2) (e4 t0 t1 t2 t3) r k p q = true) (hR : ∀ k I, k < 5 → known k I = true → Rare (cpat k I)) : Rare (Pat Q F) := by
  unfold fit at h
  rw [Bool.and_eq_true] at h
  refine (((hR k _ hk h.2).pg hp hq hpq).re hs ht).mono ?_
  intro C _ hC
  have hm : ∀ u, u < 7 → Q u ∈ [Q 0, Q 1, Q 2, Q 3, Q 4, Q 5, Q 6] := by
    intro u hu
    rcases lt7 hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hc : ∀ u, u < 7 → rk [Q 0, Q 1, Q 2, Q 3, Q 4, Q 5, Q 6] (Q (lab (e3 s0 s1 s2) (e4 t0 t1 t2 t3) u)) = rot r (can k u) := fun u hu =>
    Nat.eq_of_beq_eq_true (List.all_eq_true.1 h.1 u (mem_seven hu))
  have hl := lab_lt hs ht
  constructor
  · intro u v w hu hv hw
    show cyc (zz (fun a => C.x (e3 s0 s1 s2 a)) (fun b => C.y (e4 t0 t1 t2 t3 b)) u) (zz (fun a => C.x (e3 s0 s1 s2 a)) (fun b => C.y (e4 t0 t1 t2 t3 b)) v)
      (zz (fun a => C.x (e3 s0 s1 s2 a)) (fun b => C.y (e4 t0 t1 t2 t3 b)) w) = _
    rw [zz_re hs, zz_re hs, zz_re hs, hC.1 _ _ _ (hl u) (hl v) (hl w), ← rk_cyc (hm _ (hl u)) (hm _ (hl v)) (hm _ (hl w)), hc u hu, hc v hv, hc w hw]
    exact rot_cyc r _ _ _ hr (can_lt hk hu) (can_lt hk hv) (can_lt hk hw)
  · intro a b ha hb
    obtain ⟨e1, e2, e3'⟩ := ed_spec ha hb
    show rn p q (C.c (e3 s0 s1 s2 a) (e4 t0 t1 t2 t3 b)) = up (pk12 fun e => rn p q (F (e3 s0 s1 s2 (ent eaL e)) (e4 t0 t1 t2 t3 (ent ebL e)))) (ed a b)
    rw [up_pk12 (fun e => rn p q (F (e3 s0 s1 s2 (ent eaL e)) (e4 t0 t1 t2 t3 (ent ebL e)))) (fun e => rn_lt _ _ _) e1, e2, e3', hC.2 _ _ (e3_lt hs a) (e4_lt ht b)]

/-! ## Witnesses -/
def w0 (c : Nat) : Nat := Nat.mod c 2
def w1 (c : Nat) : Nat := Nat.mod (Nat.div c 2) 24
def w2 (c : Nat) : Nat := Nat.mod (Nat.div c 48) 6
def w3 (c : Nat) : Nat := Nat.mod (Nat.div c 288) 24
def w4 (c : Nat) : Nat := Nat.mod (Nat.div c 6912) 7
def w5 (c : Nat) : Nat := Nat.mod (Nat.div c 48384) 5
def w6 (c : Nat) : Nat := Nat.mod (Nat.div c 241920) 6
noncomputable def q3 (i : Nat) : List Nat := ix [] perms3 i
noncomputable def q4 (i : Nat) : List Nat := ix [] perms4 i
noncomputable def q2 (i : Nat) : List Nat := ix [] pairs i
/-- Two copies of the vertex number 1 of the first part or of the vertex number 2 of the second part, after a change of the names; the result is a pattern with the property `known`. -/
noncomputable def step (known : Nat → Nat → Bool) (k I c : Nat) : Bool :=
  bif Nat.beq (w0 c) 0 then
    fit known (tw 1 2 fun u => can k (lab (pl3 (q3 (Nat.mod (w1 c) 6))) (pl4 [0, 1, 2, 3]) u)) (fun a b => up I (ed (pl3 (q3 (Nat.mod (w1 c) 6)) (rt 1 2 a)) (pl4 [0, 1, 2, 3] b)))
      (pl3 (q3 (w2 c))) (pl4 (q4 (w3 c))) (w4 c) (w5 c) (ent (q2 (w6 c)) 0) (ent (q2 (w6 c)) 1)
  else
    fit known (tw 5 6 fun u => can k (lab (pl3 [0, 1, 2]) (pl4 (q4 (w1 c))) u)) (fun a b => up I (ed (pl3 [0, 1, 2] a) (pl4 (q4 (w1 c)) (rt 2 3 b))))
      (pl3 (q3 (w2 c))) (pl4 (q4 (w3 c))) (w4 c) (w5 c) (ent (q2 (w6 c)) 0) (ent (q2 (w6 c)) 1)
theorem q3_ok (i : Nat) (h : i < 6) : P3 (ent (q3 i) 0) (ent (q3 i) 1) (ent (q3 i) 2) := by
  have k : ∀ i, i < 6 → P3 (ent (q3 i) 0) (ent (q3 i) 1) (ent (q3 i) 2) := by decide +kernel
  exact k i h
theorem q4_ok (i : Nat) (h : i < 24) : P4 (ent (q4 i) 0) (ent (q4 i) 1) (ent (q4 i) 2) (ent (q4 i) 3) := by
  have k : ∀ i, i < 24 → P4 (ent (q4 i) 0) (ent (q4 i) 1) (ent (q4 i) 2) (ent (q4 i) 3) := by decide +kernel
  exact k i h
theorem q2_ok (i : Nat) (h : i < 6) : ent (q2 i) 0 < 3 ∧ ent (q2 i) 1 < 3 ∧ ent (q2 i) 0 ≠ ent (q2 i) 1 := by
  have k : ∀ i, i < 6 → ent (q2 i) 0 < 3 ∧ ent (q2 i) 1 < 3 ∧ ent (q2 i) 0 ≠ ent (q2 i) 1 := by decide +kernel
  exact k i h
/-- other names in a pattern -/
theorem Rare.names {k I s0 s1 s2 t0 t1 t2 t3 : Nat} (hs : P3 s0 s1 s2) (ht : P4 t0 t1 t2 t3)
    (h : Rare (Pat (fun u => can k (lab (e3 s0 s1 s2) (e4 t0 t1 t2 t3) u)) fun a b => up I (ed (e3 s0 s1 s2 a) (e4 t0 t1 t2 t3 b)))) : Rare (cpat k I) := by
  refine (h.re hs ht).mono fun C _ hC => ⟨fun u v w hu hv hw => ?_, fun a b ha hb => hC.2 _ _ (e3_lt hs a) (e4_lt ht b)⟩
  show cyc (zz (fun a => C.x (e3 s0 s1 s2 a)) (fun b => C.y (e4 t0 t1 t2 t3 b)) u) (zz (fun a => C.x (e3 s0 s1 s2 a)) (fun b => C.y (e4 t0 t1 t2 t3 b)) v)
    (zz (fun a => C.x (e3 s0 s1 s2 a)) (fun b => C.y (e4 t0 t1 t2 t3 b)) w) = _
  rw [zz_re hs, zz_re hs, zz_re hs]
  exact hC.1 _ _ _ (lab_lt hs ht u) (lab_lt hs ht v) (lab_lt hs ht w)
theorem lab_inj {s0 s1 s2 t0 t1 t2 t3 : Nat} (hs : P3 s0 s1 s2) (ht : P4 t0 t1 t2 t3) {u v : Nat} (hu : u < 7) (hv : v < 7) (h : u ≠ v) : lab (e3 s0 s1 s2) (e4 t0 t1 t2 t3) u ≠ lab (e3 s0 s1 s2) (e4 t0 t1 t2 t3) v := by
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := hs
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := ht
  have l0 : lab (e3 s0 s1 s2) (e4 t0 t1 t2 t3) 0 = s0 := rfl
  have l1 : lab (e3 s0 s1 s2) (e4 t0 t1 t2 t3) 1 = s1 := rfl
  have l2 : lab (e3 s0 s1 s2) (e4 t0 t1 t2 t3) 2 = s2 := rfl
  have l3 : lab (e3 s0 s1 s2) (e4 t0 t1 t2 t3) 3 = t0 + 3 := rfl
  have l4 : lab (e3 s0 s1 s2) (e4 t0 t1 t2 t3) 4 = t1 + 3 := rfl
  have l5 : lab (e3 s0 s1 s2) (e4 t0 t1 t2 t3) 5 = t2 + 3 := rfl
  have l6 : lab (e3 s0 s1 s2) (e4 t0 t1 t2 t3) 6 = t3 + 3 := rfl
  rcases lt7 hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases lt7 hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [l0, l1, l2, l3, l4, l5, l6] <;> omega
theorem step_rare {known : Nat → Nat → Bool} {k I c : Nat} (hk : k < 5) (h : step known k I c = true) (hR : ∀ k I, k < 5 → known k I = true → Rare (cpat k I)) : Rare (cpat k I) := by
  have h2 := q3_ok (w2 c) (Nat.mod_lt _ (by decide))
  have h3 := q4_ok (w3 c) (Nat.mod_lt _ (by decide))
  have h4 : w4 c < 7 := Nat.mod_lt _ (by decide)
  have h5 : w5 c < 5 := Nat.mod_lt _ (by decide)
  have h6 := q2_ok (w6 c) (Nat.mod_lt _ (by decide))
  unfold step at h
  cases e : Nat.beq (w0 c) 0
  · rw [e, Bool.cond_false] at h
    have h1 := q4_ok (w1 c) (Nat.mod_lt _ (by decide))
    have hid : P3 0 1 2 := by decide
    refine Rare.names hid h1 (Rare.patB ?_ ?_)
    · intro u v hu hv huv
      exact can_inj hk _ _ (lab_lt hid h1 u) (lab_lt hid h1 v) (lab_inj hid h1 hu hv huv)
    · exact fit_rare h2 h3 h4 h5 h6.1 h6.2.1 h6.2.2 h hR
  · rw [e, Bool.cond_true] at h
    have h1 := q3_ok (Nat.mod (w1 c) 6) (Nat.mod_lt _ (by decide))
    have hid : P4 0 1 2 3 := by decide
    refine Rare.names h1 hid (Rare.patA ?_ ?_)
    · intro u v hu hv huv
      exact can_inj hk _ _ (lab_lt h1 hid u) (lab_lt h1 hid v) (lab_inj h1 hid hu hv huv)
    · exact fit_rare h2 h3 h4 h5 h6.1 h6.2.1 h6.2.2 h hR
end BookCrossing.Stable
