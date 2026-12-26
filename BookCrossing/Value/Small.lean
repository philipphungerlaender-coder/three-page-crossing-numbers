import BookCrossing.Value.Plus
/-!
# The special corner next to a group with slack

Let `m % 3 = n % 3 = 1`. The groups `A_c`, `B_(c+1)`, `B_(c+2)` have `a - 2`, `b - 1`, `b - 1` vertices and the other three groups `a`, `a`, `b`.
A wrong edge at the left end of `B_(c+1)` would gain `b - 1` if the slack could be used at every vertex of `A_(c+2)`. But then either the words of these vertices cost something, or the page `f = 2` occurs between
the first vertex `p` of `A_(c+2)` and a vertex of `B_c`, and this costs something for every other vertex of `B_c`.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

theorem wB_zero : ∀ (j i g g' : Fin 3), bi (Nat.beq (wB j.val i.val g.val g'.val) 0) = bi (Nat.beq i.val j.val) - bi (Nat.beq i.val j.val && Nat.beq g.val 1) - bi (Nat.beq i.val j.val && Nat.beq g.val 2) + bi (Nat.beq i.val (pl j.val 2) && Nat.beq g'.val 1) := by decide +kernel
theorem wA_zero : ∀ (i j g g' : Fin 3), bi (Nat.beq (wA i.val j.val g.val g'.val) 0) = bi (Nat.beq j.val i.val) - bi (Nat.beq j.val i.val && Nat.beq g'.val 2) - bi (Nat.beq j.val i.val && Nat.beq g'.val 1) + bi (Nat.beq j.val (pl i.val 1) && Nat.beq g.val 2) := by decide +kernel

theorem posq_pred {x : Int} (h : 0 ≤ x) : posq (x - 1) = x * x - x := by
  rcases (by omega : x = 0 ∨ 1 ≤ x) with r | r
  · subst r; decide
  · unfold posq; rw [pos_of_nonneg (by omega)]; grind
theorem posq_self {x : Int} (h : 0 ≤ x) : posq x = x * x + x := by unfold posq; rw [pos_of_nonneg h]

/-- a pair of vertices of the second part in the group `c` -/
theorem gb_two {a r r2 l l0 g0 g1 g2 : Int} (hr : 0 ≤ r) (hr2 : 0 ≤ r2) (hl : 0 ≤ l) (h1 : g1 = a + r + l) (h0 : g0 = a - 2 - r - r2 + l0) (hs : g0 + g1 + g2 = 3 * a - 2) (hd : l0 = 0 ∨ 1 ≤ l) :
    2 ≤ g0 * g0 + g1 * g1 + g2 * g2 - (3 * a - 2) - tri a 2 - posq r - posq l := by
  rw [posq_self hr, posq_self hl]
  have e2 : g2 = 3 * a - 2 - g0 - g1 := by omega
  obtain ⟨y, hy⟩ : ∃ y, y = -1 - r - r2 + l0 := ⟨_, rfl⟩
  have h0' : g0 = a - 1 + y := by omega
  have id : g0 * g0 + g1 * g1 + g2 * g2 - (3 * a - 2) - tri a 2 - (r * r + r) - (l * l + l) = 2 * (r * l) + r + l + y * y + (r + l + y) * (r + l + y) := by
    rw [e2, h1, h0']; unfold tri; grind
  rw [id]
  have p1 := Int.mul_nonneg hr hl
  rcases hd with d | d
  · subst d
    have y1 : y = -(1 + r + r2) := by omega
    have p2 := Int.mul_nonneg hr hr2
    have p3 := mul_self_nonneg r
    have p4 := mul_self_nonneg r2
    have p5 : 0 ≤ (l - r2) * (l - r2) - (l - r2) := by
      rcases (by omega : 0 ≤ l - r2 ∨ l - r2 ≤ 0) with g | g
      · have := le_sq g; omega
      · have := mul_self_nonneg (l - r2); omega
    subst y1; grind
  · have p2 := mul_self_nonneg y
    have p3 := mul_self_nonneg (r + l + y)
    by_cases g : y = 0
    · subst g
      have := Int.mul_le_mul (by omega : 1 ≤ r + l) (by omega : 1 ≤ r + l) (by omega) (by omega)
      simp only [Int.add_zero]; omega
    · have : 1 ≤ y * y := by
        rcases (by omega : 1 ≤ y ∨ y ≤ -1) with g | g
        · have := Int.mul_le_mul g g (by omega) (by omega); omega
        · have := Int.mul_nonneg (by omega : 0 ≤ -y - 1) (by omega : 0 ≤ -y); grind
      omega
/-- a pair of vertices of the first part in the group `c + 2` -/
theorem ga_two {b u u2 s s1 g0 g1 g2 : Int} (hu : 0 ≤ u) (hs1 : 0 ≤ s1) (h2 : g2 = b - 1 + u + s) (h0 : g0 = b - 1 - s - s1 + u2) (hs : g0 + g1 + g2 = 3 * b - 2) (h1 : 1 ≤ s) (hd : u2 = 0 ∨ 1 ≤ u) :
    2 ≤ g0 * g0 + g1 * g1 + g2 * g2 - (3 * b - 2) - tri b 2 - posq (u - 1) - posq (s - 1) := by
  rw [posq_pred hu, posq_pred (by omega)]
  have e2 : g1 = 3 * b - 2 - g0 - g2 := by omega
  obtain ⟨y, hy⟩ : ∃ y, y = -s - s1 + u2 := ⟨_, rfl⟩
  have h0' : g0 = b - 1 + y := by omega
  have id : g0 * g0 + g1 * g1 + g2 * g2 - (3 * b - 2) - tri b 2 - (u * u - u) - (s * s - s) = 2 * (u * s) + u + s - 1 + y * y + (1 - u - s - y) * (1 - u - s - y) := by
    rw [e2, h2, h0']; unfold tri; grind
  rw [id]
  have p2 := mul_self_nonneg y
  have p3 := mul_self_nonneg (1 - u - s - y)
  rcases (by omega : 1 ≤ u ∨ u = 0) with d | d
  · have := Int.mul_le_mul d h1 (by omega) (by omega); omega
  · have d2 : u2 = 0 := by omega
    subst d d2
    have y1 : y = -(s + s1) := by omega
    have q1 := Int.mul_le_mul (by omega : 1 ≤ s + s1) (by omega : 1 ≤ s + s1) (by omega) (by omega)
    have q2 := Int.mul_le_mul (by omega : 1 ≤ 1 + s1) (by omega : 1 ≤ 1 + s1) (by omega) (by omega)
    subst y1; grind

theorem su_ex {n : Nat} {P : Fin n → Bool} (h : 1 ≤ su fun w => bi (P w)) : ∃ w, P w = true := by
  by_cases g : ∃ w, P w = true
  · exact g
  · rw [su_zero fun w => bi_false (Bool.eq_false_iff.2 fun e => g ⟨w, e⟩)] at h; omega
theorem ex_su {n : Nat} {P : Fin n → Bool} {w : Fin n} (h : P w = true) : 1 ≤ su fun w => bi (P w) := by
  have := one_le_su (E := fun w => bi (P w)) (fun _ => bi_nonneg _) w
  rw [bi_true h] at this; exact this

/-- the slack that is not used at the vertices behind `q0` -/
theorem cap_rest {n : Nat} {R : Fin n → Fin n → Bool} (E y t : Fin n → Int) (hE : ∀ q, 0 ≤ E q) (ht : ∀ v w, R v w = true → t v = t w) {q0 : Fin n} (h0 : 1 ≤ E q0) :
    (su fun q => E q * su fun w => bi (R q w) * (y w - pos (y w - t w))) + (su fun w => bi (R q0 w) * (t w - (y w - pos (y w - t w)))) ≤ su fun q => E q * (rg R q * t q) := by
  have nn : ∀ q, 0 ≤ su fun w => bi (R q w) * (t w - (y w - pos (y w - t w))) := fun q => su_nonneg fun w => Int.mul_nonneg (bi_nonneg _) (by have := le_pos (y w - t w); omega)
  have e : (su fun q => E q * (rg R q * t q)) = (su fun q => E q * su fun w => bi (R q w) * (y w - pos (y w - t w))) + su fun q => E q * su fun w => bi (R q w) * (t w - (y w - pos (y w - t w))) := by
    rw [← su_add]
    refine su_congr fun q => ?_
    rw [← Int.mul_add, ← su_add]
    congr 1
    unfold rg
    rw [← su_smul']
    refine su_congr fun w => ?_
    rw [← Int.mul_add]
    exact bi_mul_congr fun r => by rw [ht q w r]; omega
  have k := one_le_su (E := fun q => E q * su fun w => bi (R q w) * (t w - (y w - pos (y w - t w)))) (fun q => Int.mul_nonneg (hE q) (nn q)) q0
  have k2 := Int.mul_le_mul_of_nonneg_right h0 (nn q0)
  rw [e]
  have k : E q0 * (su fun w => bi (R q0 w) * (t w - (y w - pos (y w - t w)))) ≤ su fun q => E q * su fun w => bi (R q w) * (t w - (y w - pos (y w - t w))) := k
  omega

section
variable {m n L a b : Nat} (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat)
/-- wrong edges to the neighbours with the other page -/
def rh2 (v : Fin n) : Int := su fun t => bi (Nat.beq (ga sa t) (gb sb v) && Nat.beq (off D sb sa v t) 2)
def la0 (v : Fin n) : Int := su fun t => bi (Nat.beq (ga sa t) (pl (gb sb v) 2) && Nat.beq (off D sb sa v t) 1)
def mu2 (t : Fin m) : Int := su fun w => bi (Nat.beq (gb sb w) (pl (ga sa t) 1) && Nat.beq (off D sb sa w t) 2)
def si1 (t : Fin m) : Int := su fun w => bi (Nat.beq (gb sb w) (ga sa t) && Nat.beq (off D sb sa w t) 1)
variable {D sb sa}

theorem wB_count0 (ga_lt : ∀ s, ga sa s < 3) (ob : Ord (gb sb) (LB D sb)) {v w : Fin n} (r : LB D sb v w = true) :
    gs (WB D sb sa v w) 0 = gs (ga sa) (gb sb v) - rho (gb sb) (ga sa) (off D sb sa) v - rh2 D sb sa v + la0 D sb sa w := by
  have g := ob.grp v w r
  unfold gs rho rh2 la0
  rw [← su_sub, ← su_sub, ← su_add, ← g]
  exact su_congr fun s => wB_zero ⟨gb sb v, gb_lt sb v⟩ ⟨ga sa s, ga_lt s⟩ ⟨off D sb sa v s, off_lt D sb sa v s⟩ ⟨off D sb sa w s, off_lt D sb sa w s⟩
theorem wA_count0 (ga_lt : ∀ s, ga sa s < 3) (oa : Ord (ga sa) (LA D sa)) {s t : Fin m} (r : LA D sa s t = true) :
    gs (WA D sb sa s t) 0 = gs (gb sb) (ga sa s) - sig (gb sb) (ga sa) (off D sb sa) t - si1 D sb sa t + mu2 D sb sa s := by
  have g := oa.grp s t r
  unfold gs sig si1 mu2
  rw [← su_sub, ← su_sub, ← su_add, ← g]
  exact su_congr fun v => wA_zero ⟨ga sa s, ga_lt s⟩ ⟨gb sb v, gb_lt sb v⟩ ⟨off D sb sa v s, off_lt D sb sa v s⟩ ⟨off D sb sa v t, off_lt D sb sa v t⟩

/-- a pair in the group `c` costs something if the right vertex has no edge with the page `f = 1` to the left neighbour, or one with `f = 2` -/
theorem NearAny.gb_c (h : NearAny L a b D sb sa) (hm : m + 2 = 3 * a) {c : Nat} (t0 : sl (ga sa) a c = 2) (t1 : sl (ga sa) a (pl c 1) = 0) {v w : Fin n} (r : LB D sb v w = true) (hw : gb sb w = c)
    (hd : la0 D sb sa w = 0 ∨ 1 ≤ lam (gb sb) (ga sa) (off D sb sa) w) : 2 ≤ GB D sb sa a v w := by
  have ob := ord_b (D := D) h.rb
  have g := ob.grp v w r
  have w1 := wB_count (D := D) (sa := sa) h.ga_lt ob r
  have w0 := wB_count0 (D := D) (sa := sa) h.ga_lt ob r
  have ws := size_sum (J := WB D sb sa v w) fun s => pl_lt _ _
  have q := word_squares (WB D sb sa v w) fun s => pl_lt _ _
  have q : (su fun s => su fun t => CB D sb sa v w s t) = _ := q
  rw [g, hw] at w1 w0
  have a1 := gs_sl (ga sa) a (pl c 1)
  have a0 := gs_sl (ga sa) a c
  have tv : tb sb sa a v = 0 := by unfold tb; rw [g, hw, t1]
  have tw : tb sb sa a w = 0 := by unfold tb; rw [hw, t1]
  have k := gb_two (a := a) (r := rho (gb sb) (ga sa) (off D sb sa) v) (r2 := rh2 D sb sa v) (l := lam (gb sb) (ga sa) (off D sb sa) w) (l0 := la0 D sb sa w) (g0 := gs (WB D sb sa v w) 0) (g1 := gs (WB D sb sa v w) 1) (g2 := gs (WB D sb sa v w) 2)
    (su_nonneg fun _ => bi_nonneg _) (su_nonneg fun _ => bi_nonneg _) (su_nonneg fun _ => bi_nonneg _) (by omega) (by omega) (by omega) hd
  unfold GB
  rw [q, tv, tw, Int.sub_zero, Int.sub_zero, (by omega : (3 * a - m : Int) = 2), (by omega : (m : Int) = 3 * a - 2)]
  exact k
/-- a pair in the group `c + 2`, if the left vertex has no edge with the page `f = 2` to the right neighbour, or one with `f = 1` -/
theorem NearAny.ga_c (h : NearAny L a b D sb sa) (hn : n + 2 = 3 * b) {i : Nat} (u0 : sl (gb sb) b i = 1) (u2 : sl (gb sb) b (pl i 2) = 1) {s t : Fin m} (r : LA D sa s t = true) (hs : ga sa s = i)
    (h1 : 1 ≤ sig (gb sb) (ga sa) (off D sb sa) t) (hd : mu2 D sb sa s = 0 ∨ 1 ≤ mu (gb sb) (ga sa) (off D sb sa) s) : 2 ≤ GA D sb sa b s t := by
  have oa := ord_a (D := D) h.ra
  have g := oa.grp s t r
  have w2 := wA_count (D := D) (sb := sb) h.ga_lt oa r
  have w0 := wA_count0 (D := D) (sb := sb) h.ga_lt oa r
  have ws := size_sum (J := WA D sb sa s t) fun s => pl_lt _ _
  have q := word_squares (WA D sb sa s t) fun s => pl_lt _ _
  have q : (su fun v => su fun w => CA D sb sa v w s t) = _ := q
  rw [hs] at w2 w0
  have a1 := gs_sl (gb sb) b (pl i 2)
  have a0 := gs_sl (gb sb) b i
  have tv : ta sb sa b s = 1 := by unfold ta; rw [hs, u2]
  have tw : ta sb sa b t = 1 := by unfold ta; rw [← g, hs, u2]
  have k := ga_two (b := b) (u := mu (gb sb) (ga sa) (off D sb sa) s) (u2 := mu2 D sb sa s) (s := sig (gb sb) (ga sa) (off D sb sa) t) (s1 := si1 D sb sa t) (g0 := gs (WA D sb sa s t) 0) (g1 := gs (WA D sb sa s t) 1) (g2 := gs (WA D sb sa s t) 2)
    (su_nonneg fun _ => bi_nonneg _) (su_nonneg fun _ => bi_nonneg _) (by omega) (by omega) (by omega) h1 hd
  unfold GA
  rw [q, tv, tw, (by omega : (3 * b - n : Int) = 2), (by omega : (n : Int) = 3 * b - 2)]
  exact k

theorem sz_le (v w : Fin n) (s t : Fin m) : 0 ≤ SZ D sb sa v w s t := by
  unfold SZ s0
  cases (LB D sb v w && LA D sa s t && NI D sb sa v w s t)
  · exact Int.le_refl 0
  · exact Int.add_nonneg (bi_nonneg _) (bi_nonneg _)

/-- **What is left over at the special corner next to a group with slack.** -/
theorem NearAny.conflict (h : NearAny L a b D sb sa) (hm : m + 2 = 3 * a) (hn : n + 2 = 3 * b) (xa : excess (ga sa) a = 0) (xb : excess (gb sb) b = 0) (hI : ∀ q p, IV D sb sa q p = false) {c : Nat} (hc : c < 3)
    (t0 : sl (ga sa) a c = 2) (t1 : sl (ga sa) a (pl c 1) = 0) (t2 : sl (ga sa) a (pl c 2) = 0) (u0 : sl (gb sb) b c = 0) (u1 : sl (gb sb) b (pl c 1) = 1) (u2 : sl (gb sb) b (pl c 2) = 1)
    {p : Fin m} (hp : ga sa p = pl c 2) (lp : lf (LA D sa) p = 0) (hE : 1 ≤ ea (OL (gb sb) (ga sa) (off D sb sa)) p) {g : Int} (g1 : g ≤ a - 1) (g2 : g ≤ b - 1) :
    4 * g + 4 * valL a b D sb sa ≤ 4 * (sumL D sb sa - capBL D sb sa a - capAL D sb sa b) + 2 * (su fun v => su fun w => bi (LB D sb v w) * GB D sb sa a v w)
      + 2 * (su fun s => su fun t => bi (LA D sa s t) * GA D sb sa b s t) + 4 * Q4 (SZ D sb sa) := by
  have ob := ord_b (D := D) h.rb
  have oa := ord_a (D := D) h.ra
  have plc : pl (pl c 2) 2 = pl c 1 ∧ pl (pl c 2) 1 = c := by rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl <;> decide
  -- the slack
  have c1 := cap_sum (R := LB D sb) (eb (OL (gb sb) (ga sa) (off D sb sa))) (lam (gb sb) (ga sa) (off D sb sa)) (tb sb sa a) (eb_nonneg _) (tb_grp ob a)
  have c2 := cap_rest (R := LA D sa) (ea (OL (gb sb) (ga sa) (off D sb sa))) (sig (gb sb) (ga sa) (off D sb sa)) (ta sb sa b) (ea_nonneg _) (ta_grp oa b) hE
  have e := split_val (OL (gb sb) (ga sa) (off D sb sa)) (HL (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa)) (fun q => rg (LB D sb) q * tb sb sa a q) (fun p => rg (LA D sa) p * ta sb sa b p)
  have budget : valL a b D sb sa + (su fun t => bi (LA D sa p t) * (ta sb sa b t - (sig (gb sb) (ga sa) (off D sb sa) t - pos (sig (gb sb) (ga sa) (off D sb sa) t - ta sb sa b t)))) ≤ sumL D sb sa - capBL D sb sa a - capAL D sb sa b := by
    unfold valL edgeL sumL capBL capAL
    rw [e]; omega
  -- everything else is not negative
  have gbn : ∀ v w, 0 ≤ bi (LB D sb v w) * GB D sb sa a v w := fun v w => bi_mul_nonneg fun r => h.gb_nonneg (by omega) (by omega) xa r
  have gan : ∀ s t, 0 ≤ bi (LA D sa s t) * GA D sb sa b s t := fun s t => bi_mul_nonneg fun r => h.ga_nonneg (by omega) (by omega) xb r
  have sB : 0 ≤ su fun v => su fun w => bi (LB D sb v w) * GB D sb sa a v w := su_nonneg fun v => su_nonneg fun w => gbn v w
  have sA := one_le_su (E := fun s => su fun t => bi (LA D sa s t) * GA D sb sa b s t) (fun s => su_nonneg fun t => gan s t) p
  have sA : (su fun t => bi (LA D sa p t) * GA D sb sa b p t) ≤ su fun s => su fun t => bi (LA D sa s t) * GA D sb sa b s t := sA
  have sZ := sz_nonneg (D := D) (sb := sb) (sa := sa)
  have tap : ∀ t, LA D sa p t = true → ta sb sa b t = 1 := fun t r => by unfold ta; rw [← oa.grp p t r, hp, plc.1, u1]
  by_cases case1 : mu2 D sb sa p = 0 ∨ 1 ≤ mu (gb sb) (ga sa) (off D sb sa) p
  · -- the words of the vertices in `A_(c+2)`
    have key : 4 * rg (LA D sa) p ≤ 4 * (su fun t => bi (LA D sa p t) * (ta sb sa b t - (sig (gb sb) (ga sa) (off D sb sa) t - pos (sig (gb sb) (ga sa) (off D sb sa) t - ta sb sa b t)))) + 2 * su fun t => bi (LA D sa p t) * GA D sb sa b p t := by
      unfold rg
      rw [← su_smul, ← su_smul, ← su_smul, ← su_add]
      refine su_le fun t => ?_
      have k := bi_mul_le (p := LA D sa p t) (x := 4) (y := 4 * (ta sb sa b t - (sig (gb sb) (ga sa) (off D sb sa) t - pos (sig (gb sb) (ga sa) (off D sb sa) t - ta sb sa b t))) + 2 * GA D sb sa b p t) fun r => by
        rw [tap t r]
        have s0 : 0 ≤ sig (gb sb) (ga sa) (off D sb sa) t := su_nonneg fun _ => bi_nonneg _
        rcases (by omega : sig (gb sb) (ga sa) (off D sb sa) t = 0 ∨ 1 ≤ sig (gb sb) (ga sa) (off D sb sa) t) with z | z
        · have := h.ga_nonneg (by omega) (by omega) xb r
          rw [z, pos_of_neg (by decide)]; omega
        · have := h.ga_c hn (i := pl c 2) u2 (by rw [plc.1]; exact u1) r hp z case1
          rw [pos_of_nonneg (by omega)]; omega
      grind
    have sz := oa.size p
    rw [hp, gs_sl (ga sa) a, t2] at sz
    omega
  · -- the vertices of `B_c`
    have m0 : 0 ≤ mu (gb sb) (ga sa) (off D sb sa) p := su_nonneg fun _ => bi_nonneg _
    have m2 : 0 ≤ mu2 D sb sa p := su_nonneg fun _ => bi_nonneg _
    obtain ⟨y1, hy1⟩ := su_ex (P := fun w => Nat.beq (gb sb w) (pl (ga sa p) 1) && Nat.beq (off D sb sa w p) 2) (by unfold mu2 at m2 case1; omega)
    have hy1 := Bool.and_eq_true_iff.1 hy1
    have j1 : gb sb y1 = c := by rw [beq_iff.1 hy1.1, hp, plc.2]
    have f1 := beq_iff.1 hy1.2
    -- no edge between `p` and `B_c` has the page `f = 1`
    have no1 : ∀ w, gb sb w = c → off D sb sa w p ≠ 1 := fun w hw r => by
      have := ex_su (P := fun w => Nat.beq (gb sb w) (pl (ga sa p) 1) && Nat.beq (off D sb sa w p) 1) (w := w) (by rw [Bool.and_eq_true]; exact ⟨beq_iff.2 (by rw [hw, hp, plc.2]), beq_iff.2 r⟩)
      unfold mu at case1; omega
    -- the cost of a vertex `y`
    have cost : ∀ y, 4 * bi (LB D sb y1 y) + 4 * (bi (decide (y1 = y)) * lf (LB D sb) y) ≤ 2 * (su fun v => bi (LB D sb v y) * GB D sb sa a v y) + 4 * su fun v => su fun t => SZ D sb sa v y p t := by
      intro y
      have z1 : 0 ≤ su fun v => su fun t => SZ D sb sa v y p t := su_nonneg fun v => su_nonneg fun t => sz_le v y p t
      have z2 : 0 ≤ su fun v => bi (LB D sb v y) * GB D sb sa a v y := su_nonneg fun v => gbn v y
      -- the words with `y` on the right
      have words : gb sb y = c → (la0 D sb sa y = 0 ∨ 1 ≤ lam (gb sb) (ga sa) (off D sb sa) y) → 2 * lf (LB D sb) y ≤ su fun v => bi (LB D sb v y) * GB D sb sa a v y := fun hy hd => by
        unfold lf
        rw [← su_smul]
        refine su_le fun v => ?_
        rw [Int.mul_comm]
        exact bi_mul_le fun r => h.gb_c hm t0 t1 r hy hd
      by_cases r : y1 = y
      · subst r
        rw [ob.irr, bi_false rfl, bi_true (decide_eq_true rfl)]
        have := words j1 (Or.inr (ex_su (P := fun t => Nat.beq (ga sa t) (pl (gb sb y1) 2) && Nat.beq (off D sb sa y1 t) 2) (w := p) (by rw [Bool.and_eq_true]; exact ⟨beq_iff.2 (by rw [hp, j1]), hy1.2⟩)))
        omega
      · rw [bi_false (decide_eq_false r), Int.zero_mul]
        cases r2 : LB D sb y1 y
        · rw [bi_false rfl]; omega
        · rw [bi_true rfl]
          have hy : gb sb y = c := by rw [← ob.grp y1 y r2, j1]
          have l1 : 1 ≤ lf (LB D sb) y := ex_su (P := fun v => LB D sb v y) r2
          have n1 : 0 ≤ lam (gb sb) (ga sa) (off D sb sa) y := su_nonneg fun _ => bi_nonneg _
          have n2 : 0 ≤ la0 D sb sa y := su_nonneg fun _ => bi_nonneg _
          by_cases hd : la0 D sb sa y = 0 ∨ 1 ≤ lam (gb sb) (ga sa) (off D sb sa) y
          · have := words hy hd; omega
          · obtain ⟨s, hs⟩ := su_ex (P := fun t => Nat.beq (ga sa t) (pl (gb sb y) 2) && Nat.beq (off D sb sa y t) 1) (by unfold la0 at n2 hd; omega)
            have hs := Bool.and_eq_true_iff.1 hs
            have is : ga sa s = pl c 2 := by rw [beq_iff.1 hs.1, hy]
            have fs := beq_iff.1 hs.2
            -- the edge between `p` and `y` is normal
            have fp : off D sb sa y p = 0 := by
              have x1 := no1 y hy
              have x2 : off D sb sa y p ≠ 2 := fun x => by
                have := ex_su (P := fun t => Nat.beq (ga sa t) (pl (gb sb y) 2) && Nat.beq (off D sb sa y t) 2) (w := p) (by rw [Bool.and_eq_true]; exact ⟨beq_iff.2 (by rw [hp, hy]), beq_iff.2 x⟩)
                unfold lam at hd; omega
              have := off_lt D sb sa y p; omega
            have ps : LA D sa p s = true := by
              rcases oa.tot p s (by rw [hp, is]) with x | x | x
              · subst x; omega
              · exact x
              · have : 1 ≤ lf (LA D sa) p := ex_su (P := fun t => LA D sa t p) x
                omega
            have one : SZ D sb sa y1 y p s = 1 := by
              unfold SZ NI s0
              rw [r2, ps, hI, hI, hI, hI, j1, hp, f1, fp, fs]
              rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl <;> (generalize off D sb sa y1 s = x; cases x <;> rfl)
            have k1 := one_le_su (E := fun t => SZ D sb sa y1 y p t) (fun t => sz_le y1 y p t) s
            have k2 := one_le_su (E := fun v => su fun t => SZ D sb sa v y p t) (fun v => su_nonneg fun t => sz_le v y p t) y1
            have k1 : SZ D sb sa y1 y p s ≤ su fun t => SZ D sb sa y1 y p t := k1
            have k2 : (su fun t => SZ D sb sa y1 y p t) ≤ su fun v => su fun t => SZ D sb sa v y p t := k2
            omega
    have total := su_le cost
    rw [su_add, su_add, su_smul, su_smul, su_smul, su_smul, su_eq y1 fun y => lf (LB D sb) y] at total
    have e1 : (su fun y => su fun v => bi (LB D sb v y) * GB D sb sa a v y) = su fun v => su fun w => bi (LB D sb v w) * GB D sb sa a v w := su_comm fun y v => bi (LB D sb v y) * GB D sb sa a v y
    have e2 : (su fun y => su fun v => su fun t => SZ D sb sa v y p t) ≤ Q4 (SZ D sb sa) := by
      rw [su_comm fun y v => su fun t => SZ D sb sa v y p t]
      exact su_le fun v => su_le fun w => one_le_su (E := fun s => su fun t => SZ D sb sa v w s t) (fun s => su_nonneg fun t => sz_le v w s t) p
    have e3 : (su fun y => bi (LB D sb y1 y)) = rg (LB D sb) y1 := rfl
    have sz := ob.size y1
    rw [j1, gs_sl (gb sb) b, u0] at sz
    have sA0 : 0 ≤ su fun s => su fun t => bi (LA D sa s t) * GA D sb sa b s t := su_nonneg fun s => su_nonneg fun t => gan s t
    have bud0 : 0 ≤ su fun t => bi (LA D sa p t) * (ta sb sa b t - (sig (gb sb) (ga sa) (off D sb sa) t - pos (sig (gb sb) (ga sa) (off D sb sa) t - ta sb sa b t))) :=
      su_nonneg fun t => Int.mul_nonneg (bi_nonneg _) (by have := le_pos (sig (gb sb) (ga sa) (off D sb sa) t - ta sb sa b t); omega)
    rw [e1, e3] at total
    omega
end
end BookCrossing.Stable
