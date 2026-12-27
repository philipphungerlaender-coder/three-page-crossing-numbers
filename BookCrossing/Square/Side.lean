import BookCrossing.Square.Word
import BookCrossing.Wide.Zone
import BookCrossing.Ratio.Kappa
/-!
# The cells at one corner

From now on we have `b ≤ 3.7 a²`, and there are no pairs of vertices in the wrong order (`Cor3`). A vertex `t` of `A_{c+2}` after `p` is late if at least `k` vertices without a wrong edge to `B_c` are before it. The words of late vertices pay for all their cells.
The other vertices without a wrong edge to `B_c` are kept (`kept`), there are at most `k` of them, and `Cor3.kept_sum` is an exact bound for what their cells in `zone` save.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag BookCrossing.Ratio

section
variable {n m : Nat} {J : Fin n → Nat} {Rb : Fin n → Fin n → Bool}
/-- **The cells of two vertices** `s` before `t` -/
theorem two_rows (hb : Ord J Rb) {z : Fin n → Bool} {j : Nat} (hz : ∀ v, z v = true → J v = j) {f : Fin n → Fin m → Nat} (hf : ∀ v s, f v s < 3) (s t : Fin m) :
    2 * (rowc z f 2 s * rowc z f 2 t) ≤ ZZ Rb z f s t + rowc z f 2 t * rowc z f 2 t + rowc z f 2 t + rowc z f 2 t * rowc z f 1 t := by
  have out : ∀ (c : Nat) (t : Fin m) (v : Fin n), J v ≠ j → bi (z v && Nat.beq (f v t) c) = 0 := fun c t v h => by
    rw [show z v = false from Bool.eq_false_iff.2 fun e => h (hz v e)]; rfl
  have g1 := hb.prod (fun v => bi (z v && Nat.beq (f v s) 2)) (fun v => bi (z v && Nat.beq (f v t) 2)) j (out 2 s) (out 2 t)
  have g2 := hb.prod (fun v => bi (z v && Nat.beq (f v t) 2)) (fun v => bi (z v && Nat.beq (f v t) 2)) j (out 2 t) (out 2 t)
  have g3 := hb.prod (fun v => bi (z v && Nat.beq (f v t) 2)) (fun v => bi (z v && Nat.beq (f v t) 1)) j (out 2 t) (out 1 t)
  have e2 : (su fun v => bi (z v && Nat.beq (f v t) 2) * bi (z v && Nat.beq (f v t) 2)) = rowc z f 2 t := su_congr fun v => bi_sq _
  have e1 : (su fun v => bi (z v && Nat.beq (f v s) 2) * bi (z v && Nat.beq (f v t) 2)) ≤ rowc z f 2 t := su_le fun v => by
    have := Int.mul_le_mul_of_nonneg_right (bi_01 (z v && Nat.beq (f v s) 2)).2 (bi_nonneg (z v && Nat.beq (f v t) 2)); omega
  have e3 : 0 ≤ (su fun v => bi (z v && Nat.beq (f v t) 2) * bi (z v && Nat.beq (f v t) 1)) := su_nonneg fun v => Int.mul_nonneg (bi_nonneg _) (bi_nonneg _)
  rw [e2] at g2
  have key : 2 * (su fun v => su fun w => bi (Rb v w) * (bi (z v && Nat.beq (f v s) 2) * bi (z w && Nat.beq (f w t) 2) + bi (z v && Nat.beq (f v t) 2) * bi (z w && Nat.beq (f w s) 2))) ≤
      ZZ Rb z f s t + (su fun v => su fun w => bi (Rb v w) * (bi (z v && Nat.beq (f v t) 2) * bi (z w && Nat.beq (f w t) 2) + bi (z v && Nat.beq (f v t) 2) * bi (z w && Nat.beq (f w t) 2)))
        + su fun v => su fun w => bi (Rb v w) * (bi (z v && Nat.beq (f v t) 2) * bi (z w && Nat.beq (f w t) 1) + bi (z v && Nat.beq (f v t) 1) * bi (z w && Nat.beq (f w t) 2)) := by
    unfold ZZ
    rw [← su_smul, ← su_add, ← su_add]
    refine su_le fun v => ?_
    rw [← su_smul, ← su_add, ← su_add]
    refine su_le fun w => ?_
    cases Rb v w
    · simp only [Bool.false_and, bi_false (p := false) rfl, Int.zero_mul]; omega
    · cases z v
      · simp only [Bool.false_and, Bool.and_false, bi_false (p := false) rfl, Int.zero_mul]; omega
      · cases z w
        · simp only [Bool.false_and, Bool.and_false, bi_false (p := false) rfl, Int.zero_mul, Int.mul_zero]; omega
        · have k := skw_local ⟨f v s, hf v s⟩ ⟨f v t, hf v t⟩ ⟨f w t, hf w t⟩
          have u := Int.mul_le_mul_of_nonneg_left (bi_01 (Nat.beq (f w s) 2)).2 (bi_nonneg (Nat.beq (f v t) 2))
          unfold twoc
          simp only [Bool.true_and, bi_true (p := true) rfl, Int.one_mul]
          dsimp only at k
          grind
  unfold rowc at *
  rw [g1, g2, g3]
  omega
end

section
variable {m n L a b : Nat} {R : Int} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat} {c : Nat} {μ τ β : Int} {p s : Fin m}
/-- the same for `b ≤ 3.7 a²` -/
theorem Drw.dev_b3 (h : Drw R L a b D sb sa) (r5 : 10 * (b : Int) ≤ 37 * (a * a)) : ∃ H : Int, 0 ≤ H ∧ 10000000000 * (H * H) ≤ b ∧ H = excess (gb sb) b + 2 ∧ ∀ j, j < 3 → -H ≤ dev (gb sb) b j ∧ dev (gb sb) b j ≤ H := by
  have z := h.reg.sizes
  have y0 := excess_nonneg (gb sb) b
  have hY := h.hY
  refine ⟨excess (gb sb) b + 2, by omega, ?_, rfl, fun j hj => ?_⟩
  · -- the square
    have a0 : 0 < (a : Int) * a := Int.mul_pos (by omega) (by omega)
    have p := Int.mul_le_mul hY hY (Int.mul_nonneg (by decide) (Int.mul_nonneg (by omega) y0)) (by omega)
    have q := Int.mul_le_mul_of_nonneg_right r5 (by omega : 0 ≤ (b : Int))
    generalize excess (gb sb) b = y at *
    have k : 250000000000 * (y * y) ≤ b := by
      refine Int.le_of_mul_le_mul_left (a := (a : Int) * a) ?_ a0
      have e2 : 1000000 * ((a : Int) * y) * (1000000 * (a * y)) = 1000000000000 * (a * a * (y * y)) := by grind
      have e4 : (a : Int) * a * (250000000000 * (y * y)) = 250000000000 * (a * a * (y * y)) := Int.mul_left_comm _ _ _
      have e6 : 37 * ((a : Int) * a) * b = 37 * (a * a * b) := Int.mul_assoc _ _ _
      have e8 : 10 * (b : Int) * b = 10 * (b * b) := Int.mul_assoc _ _ _
      have e7 := Int.mul_nonneg (Int.le_of_lt a0) (mul_self_nonneg y)
      omega
    have sq := mul_self_nonneg (y - 2)
    have e5 : (y - 2) * (y - 2) = y * y - 4 * y + 4 := by grind
    have e6 : (y + 2) * (y + 2) = y * y + 4 * y + 4 := by grind
    rw [e6]; omega
  · have := dev_le (gb_lt sb) h.hn hj
    have := h.hn2
    omega
/-- **The range `b ≤ 3.7 a²`.** There are no pairs of vertices in the wrong order. -/
structure Cor3 {m n : Nat} (R : Int) (L a b : Nat) (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (c : Nat) (μ τ β : Int) (p s : Fin m) : Prop extends Cor R L a b D sb sa c μ τ β p s where
  hI : ∀ q p, IV D sb sa q p = false
  r5 : 10 * (b : Int) ≤ 37 * (a * a)
/-- the mirror image exchanges the two corners -/
theorem Cor3.mir (h : Cor3 R L a b D sb sa c μ τ β p s) : Cor3 R L a b (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) (2 - c) τ μ β s p :=
  ⟨h.toCor.mir, fun q p => by rw [mir_IV h.near]; exact h.hI q p, h.r5⟩
/-- the vertex `s` has no wrong edge to the right neighbour -/
def cln (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (s : Fin m) : Bool := decide (yr (gb sb) (ga sa) (off D sb sa) s = 0)
/-- the number of such vertices before `t` -/
def cb (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (t : Fin m) : Int := su fun s => bi (LA D sa s t && cln D sb sa s)
theorem cb_nonneg (t : Fin m) : 0 ≤ cb D sb sa t := su_nonneg fun _ => bi_nonneg _
/-- the first ones of these vertices after `p` -/
def kept (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (p : Fin m) (k : Int) (t : Fin m) : Bool := LA D sa p t && (decide (cb D sb sa t < k) && cln D sb sa t)
/-- the number of cells of `v` in these rows -/
def kc (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (p : Fin m) (k : Int) (v : Fin n) : Int := su fun t => bi (kept D sb sa p k t && Nat.beq (off D sb sa v t) 2)
theorem kc_nonneg (k : Int) (v : Fin n) : 0 ≤ kc D sb sa p k v := su_nonneg fun _ => bi_nonneg _
/-- the vertices of `zone` with a cell in these rows, and the other vertices of `B_{c+2}` with such a cell -/
def zc (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (c : Nat) (p : Fin m) (k : Int) (v : Fin n) : Bool := zone D sb sa c v && decide (1 ≤ kc D sb sa p k v)
def zb (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (c : Nat) (p : Fin m) (k : Int) (v : Fin n) : Bool := (Nat.beq (gb sb v) (pl c 2) && !zone D sb sa c v) && decide (1 ≤ kc D sb sa p k v)

theorem kept_iff {k : Int} {t : Fin m} : kept D sb sa p k t = true ↔ LA D sa p t = true ∧ cb D sb sa t < k ∧ yr (gb sb) (ga sa) (off D sb sa) t = 0 := by
  unfold kept cln; simp only [Bool.and_eq_true, decide_eq_true_eq]
theorem zc_iff {k : Int} {v : Fin n} : zc D sb sa c p k v = true ↔ zone D sb sa c v = true ∧ 1 ≤ kc D sb sa p k v := by
  unfold zc; simp only [Bool.and_eq_true, decide_eq_true_eq]
/-- the other vertices of `A_{c+2}` come after `p` -/
theorem Cor.after (h : Cor R L a b D sb sa c μ τ β p s) (t : Fin m) : LA D sa p t = (!decide (p = t) && Nat.beq (ga sa t) (pl c 2)) := by
  have oa := ord_a (D := D) h.near.ra
  by_cases it : ga sa t = pl c 2
  · rcases oa.tot p t (h.hp.trans it.symm) with e | e | e
    · subst e; rw [oa.irr, decide_eq_true rfl]; rfl
    · have g : p ≠ t := fun g => by rw [g, oa.irr] at e; exact Bool.noConfusion e
      rw [e, decide_eq_false g, it, Nat.beq_refl]; rfl
    · have := ex_su (P := fun y => LA D sa y p) e
      have := h.lp
      unfold lf at this; omega
  · rw [beq_ne it, Bool.and_false]
    cases e : LA D sa p t
    · rfl
    · exact absurd ((oa.grp p t e).symm.trans h.hp) it
/-- more vertices are before a later vertex -/
theorem Cor.cb_mono (h : Cor R L a b D sb sa c μ τ β p s) {s t : Fin m} (r : LA D sa s t = true) : cb D sb sa s ≤ cb D sb sa t := su_le fun u => bi_le fun q => by
  have q := Bool.and_eq_true_iff.1 q
  exact Bool.and_eq_true_iff.2 ⟨(ord_a (D := D) h.near.ra).tra _ _ _ q.1 r, q.2⟩
/-- the word if the first vertex has no wrong edge to `B_c` -/
theorem Cor.XA_cln (h : Cor R L a b D sb sa c μ τ β p s) {s t : Fin m} (r : LA D sa s t = true) (js : ga sa s = pl c 2) (hs : yr (gb sb) (ga sa) (off D sb sa) s = 0) : XA D sb sa b s t =
    wt3 (-β - (sig' (gb sb) (ga sa) (off D sb sa) t + sig (gb sb) (ga sa) (off D sb sa) t) + 0) (-μ - (0 + 0) + sig' (gb sb) (ga sa) (off D sb sa) t) (-τ + 0 + sig (gb sb) (ga sa) (off D sb sa) t) := by
  have z := no_edges_a.1 hs
  rw [h.XA2 r js, z.1, z.2]

/-! ## Numbers -/
/-- the numbers if `p` has no wrong edge to `B_c` -/
theorem clean_num {θ ω V nK P Q2 P2 N E E1 E2 k i S B T1 T2 Z3 A : Int} (hθ : θ = 0 ∨ θ = 1) (hk : 0 ≤ k) (a1 : T1 + T2 ≤ A) (a2 : 2 * (V * P) + 4 * ((1 + θ) * P2) + 4 * E2 ≤ T2 + Z3) (a4 : N * N = Q2 + 2 * P2)
    (a5 : 2 * (V * nK) + 2 * ((1 + θ) * Q2 + ω * N) + 4 * E1 ≤ T1) (a6 : S ≤ N + E + i * nK) (a7 : 4 * (k * N) ≤ 2 * ((1 + θ) * (N * N) + ω * N) + B) :
    4 * (k * S) + 2 * (V * (nK + P)) + 4 * (E1 + E2) ≤ A + Z3 + 4 * (k * i * nK) + 4 * (k * E) + B := by
  have m1 := Int.mul_le_mul_of_nonneg_left a6 hk
  rw [a4] at a7
  rw [Int.mul_add, Int.mul_add, ← Int.mul_assoc] at m1
  rw [Int.mul_add V]
  rcases hθ with rfl | rfl <;> omega
/-- the numbers if `p` has a wrong edge to `B_c` -/
theorem dirty_num {θ V nK P Q2 P2 N E E2 k i S T1 T2 Z3 A h b : Int} (hθ : θ = 0 ∨ θ = 1) (hk : 0 ≤ k) (hP : 0 ≤ P2) (kb : 100 * (k * k) ≤ 92 * b) (hb : 1000000 * (h * h) ≤ b) (a1 : T1 + T2 ≤ A) (a2 : 2 * (V * P) + 4 * ((1 + θ) * P2) + 4 * E2 ≤ T2 + Z3)
    (a4 : N * N = Q2 + 2 * P2) (a5 : 2 * Q2 - 4 * (h * N) ≤ T1) (a6 : S ≤ N + E + i * nK) :
    4 * (k * S) + 2 * (V * P) + 4 * E2 ≤ A + Z3 + 4 * (k * i * nK) + 4 * (k * E) + 2 * b := by
  have m1 := Int.mul_le_mul_of_nonneg_left a6 hk
  rw [Int.mul_add, Int.mul_add, ← Int.mul_assoc] at m1
  have q1 := mul_self_nonneg (N - (k + h))
  have q2 := mul_self_nonneg (k - 100 * h)
  have q3 := mul_self_nonneg h
  have e1 : (N - (k + h)) * (N - (k + h)) = N * N - 2 * (k * N) - 2 * (h * N) + (k * k + 2 * (k * h) + h * h) := by grind
  have e2 : (k - 100 * h) * (k - 100 * h) = k * k - 200 * (k * h) + 10000 * (h * h) := by grind
  rcases hθ with rfl | rfl <;> omega
/-- the first word if `p` has a wrong edge -/
theorem dirty_row {ν X h : Int} (h0 : 0 ≤ ν) (hX : 0 ≤ X) (hh : 0 ≤ h) (e : ν ≤ X + h) : 2 * (ν * ν) - 4 * (h * ν) ≤ 2 * (X * (X + 1)) := by
  have e1 : X * (X + 1) = X * X + X := by grind
  rcases (by omega : ν ≤ h ∨ h ≤ ν) with g | g
  · have := Int.mul_le_mul_of_nonneg_right g h0
    have := mul_self_nonneg X
    have := Int.mul_nonneg hh h0
    omega
  · have k := Int.mul_le_mul (by omega : ν - h ≤ X) (by omega : ν - h ≤ X) (by omega) hX
    have := mul_self_nonneg h
    have e2 : (ν - h) * (ν - h) = ν * ν - 2 * (h * ν) + h * h := by grind
    omega

/-- the number of the cells of `t` that are not in `zone`, as far as they are more than the free ones -/
def oth (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (c : Nat) (p : Fin m) (k i : Int) (t : Fin m) : Int :=
  pos (sig (gb sb) (ga sa) (off D sb sa) t - i) - pos (rowc (zc D sb sa c p k) (off D sb sa) 2 t - i)
/-- **What all cells save** in the first rows without a wrong edge to `B_c`. The sum over `oth` belongs to the cells that are not in `zone`. -/
theorem Cor3.kept_sum (h : Cor3 R L a b D sb sa c μ τ β p s) {k : Int} (hk : 0 ≤ k) (kb : 100 * (k * k) ≤ 92 * b) (hτ : 1000000 * (pos τ * pos τ) ≤ b) {K e : Nat} (hK : (K : Int) = k) (he : (e : Int) = pos (β - τ)) {S : Int}
    (hS : S = su fun t => bi (kept D sb sa p k t) * rowc (zc D sb sa c p k) (off D sb sa) 2 t) :
    4 * (k * su fun t => bi (kept D sb sa p k t) * sig (gb sb) (ga sa) (off D sb sa) t) + 2 * (vq μ τ β * su fun t => bi (kept D sb sa p k t) * cb D sb sa t) ≤
      (su fun t => bi (kept D sb sa p k t) * AA b D sb sa t) + PZ a D sb sa (zc D sb sa c p k) + 4 * (k * pos (τ - β) * su fun t => bi (kept D sb sa p k t))
        + 4 * (su fun t => bi (kept D sb sa p k t) * ((k - cb D sb sa t) * oth D sb sa c p k (pos (τ - β)) t))
        + (bi (cln D sb sa p) * (bi (decide (1 ≤ S)) * (4 * (bonus e K : Nat))) + bi (!cln D sb sa p) * (2 * b)) := by
  have hN := h.near
  have ob := ord_b (D := D) hN.rb
  have oa := ord_a (D := D) hN.ra
  obtain ⟨z, hz⟩ : ∃ z, z = zc D sb sa c p k := ⟨_, rfl⟩
  obtain ⟨KP, hKP⟩ : ∃ KP, KP = kept D sb sa p k := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν : Fin m → Int, ν = fun t => pos (rowc z (off D sb sa) 2 t - pos (τ - β)) := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε : Fin m → Int, ε = fun t => pos (sig (gb sb) (ga sa) (off D sb sa) t - pos (τ - β)) - pos (rowc z (off D sb sa) 2 t - pos (τ - β)) := ⟨_, rfl⟩
  have zj : ∀ v, z v = true → gb sb v = pl c 2 := fun v r => (zone_iff.1 (zc_iff.1 (by rw [← hz]; exact r)).1).1
  have kj : ∀ t, KP t = true → LA D sa p t = true ∧ cb D sb sa t < k ∧ yr (gb sb) (ga sa) (off D sb sa) t = 0 := fun t r => kept_iff.1 (by rw [← hKP]; exact r)
  have ki : ∀ t, KP t = true → ga sa t = pl c 2 := fun t r => h.grp_after (kj t r).1
  obtain ⟨θ, ω, hw⟩ : ∃ θ ω : Int, (θ = 0 ∧ ω = 1 ∧ e = 0) ∨ (θ = 1 ∧ ω = 2 * e ∧ 1 ≤ e) := by
    rcases Nat.eq_zero_or_pos e with g | g
    · exact ⟨0, 1, Or.inl ⟨rfl, rfl, g⟩⟩
    · exact ⟨1, 2 * e, Or.inr ⟨rfl, rfl, g⟩⟩
  have t01 : θ = 0 ∨ (θ = 1 ∧ τ < β) := hw.imp (fun g => g.1) fun g => ⟨g.1, by have := g.2.2; unfold pos at he; omega⟩
  have tω : (θ = 0 ∧ ω = 1) ∨ (θ = 1 ∧ ω = 2 * (β - τ) ∧ τ < β) := hw.imp (fun g => ⟨g.1, g.2.1⟩) fun g => by have := g.2.2; unfold pos at he; exact ⟨g.1, by omega, by omega⟩
  have fl : ∀ v s, off D sb sa v s < 3 := off_lt D sb sa
  have eo : (su fun t => bi (kept D sb sa p k t) * ((k - cb D sb sa t) * oth D sb sa c p k (pos (τ - β)) t)) = k * (su fun t => bi (KP t) * ε t) - su fun t => bi (KP t) * (cb D sb sa t * ε t) := by
    rw [← su_smul, ← su_sub]
    refine su_congr fun t => ?_
    unfold oth
    rw [hKP, hε, hz]; grind
  rw [eo]
  rw [← hz] at hS ⊢
  rw [← hKP] at hS ⊢
  -- the other cells
  have ε0 : ∀ t, KP t = true → 0 ≤ ε t ∧ sig (gb sb) (ga sa) (off D sb sa) t ≤ ν t + ε t + pos (τ - β) := fun t r => by
    have rl := (rowc_le (D := D) (sa := sa) zj (ki t r)).1
    rw [hε, hν]; dsimp only
    unfold pos; omega
  -- the pairs of vertices
  have a1 : (su fun t => bi (KP t) * XA D sb sa b p t) + (su fun s => su fun t => bi (LA D sa s t && (KP s && KP t)) * XA D sb sa b s t) ≤ su fun t => bi (KP t) * AA b D sb sa t := by
    rw [su_comm fun s t => bi (LA D sa s t && (KP s && KP t)) * XA D sb sa b s t, ← su_add]
    refine su_le fun t => ?_
    cases r : KP t
    · rw [bi_false (p := false) rfl, su_zero fun s => by rw [Bool.and_false, Bool.and_false]; exact Int.zero_mul _]; omega
    · rw [bi_true (p := true) rfl, Int.one_mul, Int.one_mul]
      unfold AA
      rw [← su_eq p fun s => XA D sb sa b s t, ← su_add]
      refine su_le fun s => ?_
      have n0 := XA_nonneg (D := D) (sb := sb) (sa := sa) (b := b) s t
      by_cases g : p = s
      · subst g
        have : KP p = false := Bool.eq_false_iff.2 fun q => by have := (kj p q).1; rw [oa.irr] at this; exact Bool.noConfusion this
        rw [this, (kj t r).1, decide_eq_true rfl, show bi (true && (false && true)) = 0 from rfl, Int.zero_mul, Int.add_zero]; exact Int.le_refl _
      · rw [decide_eq_false g, bi_false (p := false) rfl, Int.zero_mul, Int.zero_add]
        exact Int.mul_le_mul_of_nonneg_right (bi_le fun q => (Bool.and_eq_true_iff.1 q).1) n0
  have a2 : 2 * (vq μ τ β * su fun s => su fun t => bi (LA D sa s t && (KP s && KP t))) + 4 * ((1 + θ) * su fun s => su fun t => bi (LA D sa s t && (KP s && KP t)) * (ν s * ν t))
        + 4 * (su fun s => su fun t => bi (LA D sa s t && (KP s && KP t)) * ε t) ≤
      (su fun s => su fun t => bi (LA D sa s t && (KP s && KP t)) * XA D sb sa b s t) + 4 * su fun s => su fun t => bi (LA D sa s t && (KP s && KP t)) * ZZ (LB D sb) z (off D sb sa) s t := by
    rw [← su_smul, ← su_smul, ← su_smul, ← su_smul, ← su_smul, ← su_smul, ← su_add, ← su_add, ← su_add]
    refine su_le fun s => ?_
    rw [← su_smul, ← su_smul, ← su_smul, ← su_smul, ← su_smul, ← su_smul, ← su_add, ← su_add, ← su_add]
    refine su_le fun t => ?_
    cases r : (LA D sa s t && (KP s && KP t))
    · rw [bi_false (p := false) rfl]; simp only [Int.zero_mul, Int.mul_zero]; omega
    · simp only [Bool.and_eq_true] at r
      rw [bi_true (p := true) rfl]
      simp only [Int.one_mul, Int.mul_one]
      have it := ki t r.2.2
      have rl := rowc_le (D := D) (sa := sa) zj it
      rw [h.XA_cln r.1 (ki s r.2.1) (kj s r.2.1).2.2, hν, hε]
      have k0 := pair_num (μ := μ) (u := sig (gb sb) (ga sa) (off D sb sa) t - rowc z (off D sb sa) 2 t) t01 (rowc_nonneg _ _ _ _) (rowc_nonneg _ _ _ _) (by omega) (by omega : _ ≤ sig (gb sb) (ga sa) (off D sb sa) t) rl.2 (ZZ_nonneg _ _ _ _) (two_rows ob zj fl s t)
      rw [show rowc z (off D sb sa) 2 t + (sig (gb sb) (ga sa) (off D sb sa) t - rowc z (off D sb sa) 2 t) = sig (gb sb) (ga sa) (off D sb sa) t by omega] at k0
      exact k0
  have a3 : 4 * (su fun s => su fun t => bi (LA D sa s t && (KP s && KP t)) * ZZ (LB D sb) z (off D sb sa) s t) ≤ PZ a D sb sa z :=
    h.pz_ge (fun v r => ⟨(zc_iff.1 (by rw [← hz]; exact r)).1, h.hI v⟩) ki
  have a4 := rows_sq (Ra := LA D sa) oa ki ν
  have ν0 : ∀ t, 0 ≤ ν t := fun t => by rw [hν]; exact pos_nonneg _
  have nP : 0 ≤ su fun s => su fun t => bi (LA D sa s t && (KP s && KP t)) * (ν s * ν t) := su_nonneg fun s => su_nonneg fun t => Int.mul_nonneg (bi_nonneg _) (Int.mul_nonneg (ν0 s) (ν0 t))
  have a6 : (su fun t => bi (KP t) * sig (gb sb) (ga sa) (off D sb sa) t) ≤ (su fun t => bi (KP t) * ν t) + (su fun t => bi (KP t) * ε t) + pos (τ - β) * su fun t => bi (KP t) := by
    rw [← su_smul, ← su_add, ← su_add]
    refine su_le fun t => ?_
    have := bi_mul_le (p := KP t) (x := sig (gb sb) (ga sa) (off D sb sa) t) (y := ν t + ε t + pos (τ - β)) fun r => (ε0 t r).2
    rw [Int.mul_add, Int.mul_add, Int.mul_comm _ (pos (τ - β))] at this; exact this
  -- the vertices without wrong edges before `t`
  have a8 : ∀ t, KP t = true → cb D sb sa t ≤ bi (cln D sb sa p) + su fun s => bi (LA D sa s t && (KP s && KP t)) := fun t r => by
    rw [← su_eq p fun s => bi (cln D sb sa s), ← su_add]
    refine su_le fun s => ?_
    cases q : (LA D sa s t && cln D sb sa s)
    · exact Int.add_nonneg (Int.mul_nonneg (bi_nonneg _) (bi_nonneg _)) (bi_nonneg _)
    · have q := Bool.and_eq_true_iff.1 q
      by_cases g : p = s
      · subst g
        have := bi_nonneg (LA D sa p t && (KP p && KP t))
        rw [decide_eq_true rfl, q.2, bi_true (p := true) rfl]; omega
      · have g1 : LA D sa p s = true := by
          rw [h.after s, decide_eq_false g, beq_iff.2 ((oa.grp s t q.1).trans (ki t r))]; rfl
        have g2 : KP s = true := by
          rw [hKP, kept_iff]
          have := h.cb_mono q.1
          have := (kj t r).2.1
          exact ⟨g1, by omega, of_decide_eq_true q.2⟩
        have := Int.mul_nonneg (bi_nonneg (decide (p = s))) (bi_nonneg (cln D sb sa s))
        rw [q.1, g2, r]
        show 1 ≤ _ + 1
        omega
  have a9 : ∀ F : Fin m → Int, (∀ t, KP t = true → 0 ≤ F t) → (su fun t => bi (KP t) * (cb D sb sa t * F t)) ≤ bi (cln D sb sa p) * (su fun t => bi (KP t) * F t) + su fun s => su fun t => bi (LA D sa s t && (KP s && KP t)) * F t := fun F hF => by
    rw [su_comm fun s t => bi (LA D sa s t && (KP s && KP t)) * F t, ← su_smul, ← su_add]
    refine su_le fun t => ?_
    rw [su_smul']
    cases r : KP t
    · rw [bi_false (p := false) rfl, Int.zero_mul, Int.zero_mul, Int.mul_zero, Int.zero_add, su_zero fun s => by rw [Bool.and_false, Bool.and_false]; rfl, Int.zero_mul]; exact Int.le_refl _
    · rw [bi_true (p := true) rfl, Int.one_mul, Int.one_mul, ← Int.add_mul]
      have := a8 t r
      rw [r] at this
      exact Int.mul_le_mul_of_nonneg_right this (hF t r)
  have b1 := a9 (fun _ => 1) fun _ _ => by decide
  have b2 := a9 ε fun t r => (ε0 t r).1
  have e1 : ∀ x : Fin m → Int, (su fun t => bi (KP t) * (x t * (fun _ => 1) t)) = su fun t => bi (KP t) * x t := fun x => su_congr fun t => by rw [Int.mul_one]
  have e2 : (su fun t => bi (KP t) * (fun _ => (1 : Int)) t) = su fun t => bi (KP t) := su_congr fun t => Int.mul_one _
  have e3 : (su fun s => su fun t => bi (LA D sa s t && (KP s && KP t)) * (fun _ => (1 : Int)) t) = su fun s => su fun t => bi (LA D sa s t && (KP s && KP t)) := su_congr fun s => su_congr fun t => Int.mul_one _
  rw [e1, e2, e3] at b1
  have b1' := Int.mul_le_mul_of_nonneg_left b1 (vq_nonneg μ τ β)
  cases r : cln D sb sa p
  · -- `p` has a wrong edge
    rw [r, bi_false (p := false) rfl, Int.zero_mul, Int.zero_add] at b1' b2
    rw [bi_false (p := false) rfl, Int.zero_mul, Bool.not_false, bi_true (p := true) rfl, Int.one_mul, Int.zero_add]
    have a5 : 2 * (su fun t => bi (KP t) * (ν t * ν t)) - 4 * (pos τ * su fun t => bi (KP t) * ν t) ≤ su fun t => bi (KP t) * XA D sb sa b p t := by
      rw [← su_smul, ← su_smul, ← su_smul, ← su_sub]
      refine su_le fun t => ?_
      have := bi_mul_le (p := KP t) (x := 2 * (ν t * ν t) - 4 * (pos τ * ν t)) (y := XA D sb sa b p t) fun r => by
        refine Int.le_trans ?_ (h.XA_low (kj t r).1 h.hp)
        have rl := rowc_le (D := D) (sa := sa) zj (ki t r)
        refine dirty_row (ν0 t) (pos_nonneg _) (pos_nonneg _) ?_
        rw [hν]; dsimp only
        have := rowc_nonneg z (off D sb sa) 2 t
        unfold pos; omega
      refine Int.le_trans (Int.le_of_eq ?_) this
      grind
    have k9 := dirty_num (V := vq μ τ β) (by omega) hk nP kb hτ a1 (Int.le_trans a2 (Int.add_le_add_left a3 _)) a4 a5 a6
    rw [Int.mul_sub]
    omega
  · rw [r, bi_true (p := true) rfl, Int.one_mul] at b1' b2
    rw [bi_true (p := true) rfl, Int.one_mul, Bool.not_true, bi_false (p := false) rfl, Int.zero_mul, Int.add_zero]
    have a5 : 2 * (vq μ τ β * su fun t => bi (KP t)) + 2 * ((1 + θ) * (su fun t => bi (KP t) * (ν t * ν t)) + ω * su fun t => bi (KP t) * ν t) + 4 * (su fun t => bi (KP t) * ε t) ≤ su fun t => bi (KP t) * XA D sb sa b p t := by
      rw [← su_smul, ← su_smul, ← su_smul, ← su_smul, ← su_add, ← su_smul, ← su_smul, ← su_add, ← su_add]
      refine su_le fun t => ?_
      have := bi_mul_le (p := KP t) (x := 2 * vq μ τ β + 2 * ((1 + θ) * (ν t * ν t) + ω * ν t) + 4 * ε t) (y := XA D sb sa b p t) fun q => by
        have rl := rowc_le (D := D) (sa := sa) zj (ki t q)
        have g : yr (gb sb) (ga sa) (off D sb sa) p = 0 := of_decide_eq_true r
        rw [h.XA_cln (kj t q).1 h.hp g, hν, hε]
        have k0 := head_num (μ := μ) (u := sig (gb sb) (ga sa) (off D sb sa) t - rowc z (off D sb sa) 2 t) tω (rowc_nonneg z (off D sb sa) 2 t) (by omega) (by omega : _ ≤ sig (gb sb) (ga sa) (off D sb sa) t) (edges_a (J := gb sb) (I := ga sa) (f := off D sb sa) t).2.2.2
        rw [show rowc z (off D sb sa) 2 t + (sig (gb sb) (ga sa) (off D sb sa) t - rowc z (off D sb sa) 2 t) = sig (gb sb) (ga sa) (off D sb sa) t by omega] at k0
        exact k0
      refine Int.le_trans (Int.le_of_eq ?_) this
      grind
    have N0 : 0 ≤ su fun t => bi (KP t) * ν t := su_nonneg fun t => Int.mul_nonneg (bi_nonneg _) (ν0 t)
    have a7 := Ratio.bonus_ge hw (k := K) N0
    rw [hK] at a7
    rw [Int.mul_sub]
    by_cases g : 1 ≤ S
    · rw [decide_eq_true g, bi_true (p := true) rfl, Int.one_mul]
      have k9 := clean_num (V := vq μ τ β) (by omega) hk a1 (Int.le_trans a2 (Int.add_le_add_left a3 _)) a4 a5 a6 a7
      omega
    · rw [decide_eq_false g, bi_false (p := false) rfl, Int.zero_mul]
      have z0 : ∀ t, bi (KP t) * ν t = 0 := fun t => by
        cases q : KP t
        · exact Int.zero_mul _
        · have k1 := su_ge (F := fun t => bi (KP t) * rowc z (off D sb sa) 2 t) (fun t => Int.mul_nonneg (bi_nonneg _) (rowc_nonneg _ _ _ _)) t
          rw [← hS, q, bi_true (p := true) rfl, Int.one_mul] at k1
          have : pos (rowc z (off D sb sa) 2 t - pos (τ - β)) = 0 := by unfold pos; omega
          rw [hν]; dsimp only; rw [this, Int.mul_zero]
      have k9 := clean_num (V := vq μ τ β) (B := 0) (by omega) hk a1 (Int.le_trans a2 (Int.add_le_add_left a3 _)) a4 a5 a6 (by rw [su_zero z0]; simp)
      omega
end
end BookCrossing.Stable
