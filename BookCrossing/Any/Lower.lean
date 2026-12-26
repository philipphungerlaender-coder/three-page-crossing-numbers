import BookCrossing.Any.Combine
/-!
# Lower bounds for drawings close to the normal drawing, for all `m` and `n`
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

/-- `2 * ⌊(m - 1) (m - 2) / 6⌋` for `m = 3 a - d` with `d = 0, 1, 2` -/
def tri (a d : Int) : Int := 3 * (a * a) - (2 * d + 3) * a + 2 * d

theorem three_squares {a d u v w : Int} (hd : d = 0 ∨ d = 1 ∨ d = 2) (h : u + v + w = 3 * a - d) : 2 * tri a d + 3 * (pos (u - a) * pos (u - a)) ≤ 2 * (u * u + v * v + w * w - (3 * a - d)) := by
  have p1 := mul_self_nonneg (v - w)
  have p2 : v ≠ w → 1 ≤ (v - w) * (v - w) := by
    intro g
    rcases (by omega : 1 ≤ v - w ∨ 1 ≤ w - v) with r | r
    · have := Int.mul_nonneg (by omega : 0 ≤ v - w - 1) (by omega : 0 ≤ v - w); grind
    · have := Int.mul_nonneg (by omega : 0 ≤ w - v - 1) (by omega : 0 ≤ w - v); grind
  obtain ⟨e, rfl⟩ : ∃ e, u = a + e := ⟨u - a, by omega⟩
  rw [(by omega : a + e - a = e)]
  have id : 2 * ((a + e) * (a + e) + v * v + w * w - (3 * a - d)) = 2 * tri a d + 3 * (e * e) + 2 * (d * e) + d * d - 2 * d + (v - w) * (v - w) := by
    have g : v = 2 * a - d - e - w := by omega
    unfold tri; rw [g]; grind
  rw [id]
  rcases Int.le_total 0 e with r | r
  · rw [pos_of_nonneg r]
    rcases hd with rfl | rfl | rfl
    · omega
    · by_cases k : e = 0
      · have := p2 (by omega); omega
      · omega
    · omega
  · rw [pos_of_neg r]
    have s1 := mul_self_nonneg e
    rcases hd with rfl | rfl | rfl
    · omega
    · by_cases k : e = 0
      · have := p2 (by omega); subst k; omega
      · have := Int.mul_nonneg (by omega : 0 ≤ -e - 1) (by omega : 0 ≤ -3 * e); grind
    · by_cases k : e = 0
      · subst k; omega
      · by_cases k2 : e = -1
        · have := p2 (by omega); subst k2; omega
        · have := Int.mul_nonneg (by omega : 0 ≤ -e - 2) (by omega : 0 ≤ -3 * e); grind

/-- Pairs of indices with the same value. -/
theorem word_sum_any {m a : Nat} (hm : m ≤ 3 * a) (hm2 : 3 * a ≤ m + 2) (N : Fin m → Nat) (hN : ∀ s, N s < 3) {x : Nat} (hx : x < 3) :
    2 * tri a (3 * a - m) + 3 * (pos (gs N x - a) * pos (gs N x - a)) ≤ 2 * su fun s => su fun t => ne s t * bi (Nat.beq (N s) (N t)) := by
  have h1 : (su fun s => su fun t => ne s t * bi (Nat.beq (N s) (N t))) = gs N 0 * gs N 0 + gs N 1 * gs N 1 + gs N 2 * gs N 2 - m := by
    unfold gs
    rw [← su_mul, ← su_mul, ← su_mul, ← su_add, ← su_add]
    have h2 : ∀ s, (su fun t => ne s t * bi (Nat.beq (N s) (N t))) = (su fun t => bi (Nat.beq (N s) 0) * bi (Nat.beq (N t) 0)) + (su fun t => bi (Nat.beq (N s) 1) * bi (Nat.beq (N t) 1)) +
        (su fun t => bi (Nat.beq (N s) 2) * bi (Nat.beq (N t) 2)) - 1 := by
      intro s
      have h3 := su_eq s fun t => bi (Nat.beq (N s) (N t))
      rw [bi_true (Nat.beq_refl _)] at h3
      rw [← su_add, ← su_add]
      rw [show (su fun t => ne s t * bi (Nat.beq (N s) (N t))) = (su fun t => bi (Nat.beq (N s) (N t))) - su fun t => bi (decide (s = t)) * bi (Nat.beq (N s) (N t)) by
        rw [← su_sub]; exact su_congr fun t => by unfold ne; rw [Int.sub_mul, Int.one_mul], h3]
      refine congrArg (· - 1) (su_congr fun t => ?_)
      have g1 := hN s
      have g2 := hN t
      rcases (by omega : N s = 0 ∨ N s = 1 ∨ N s = 2) with e | e | e <;> rcases (by omega : N t = 0 ∨ N t = 1 ∨ N t = 2) with e' | e' | e' <;> rw [e, e'] <;> rfl
    rw [su_congr h2, su_sub, su_const, Int.one_mul]
  have h4 := size_sum hN
  have hd : (3 * a - m : Int) = 0 ∨ (3 * a - m : Int) = 1 ∨ (3 * a - m : Int) = 2 := by omega
  rw [h1]
  rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2) with rfl | rfl | rfl
  · have := three_squares (a := a) (u := gs N 0) (v := gs N 1) (w := gs N 2) hd (by omega); omega
  · have := three_squares (a := a) (u := gs N 1) (v := gs N 0) (w := gs N 2) hd (by omega); omega
  · have := three_squares (a := a) (u := gs N 2) (v := gs N 0) (w := gs N 1) hd (by omega); omega

section
variable {m n L a b : Nat} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat}
theorem NearAny.words_b (h : NearAny L a b D sb sa) (hm : m ≤ 3 * a) (hm2 : 3 * a ≤ m + 2) :
    NB D sb * (2 * tri a (3 * a - m)) + PB a D sb sa ≤ 2 * su fun v => su fun w => bi (LB D sb v w) * su fun s => su fun t => CB D sb sa v w s t := by
  unfold NB PB
  rw [← su_smul', ← su_add, ← su_smul]
  refine su_le fun v => ?_
  rw [← su_smul', ← su_add, ← su_smul]
  refine su_le fun w => ?_
  rw [← Int.mul_add, Int.mul_left_comm 2 (bi (LB D sb v w))]
  refine bi_mul_le fun r => ?_
  have g := (ord_b h.rb).grp v w r
  have e : gs (WB D sb sa v w) 1 = rho (gb sb) (ga sa) (off D sb sa) v + gs (ga sa) (pl (gb sb v) 1) + lam (gb sb) (ga sa) (off D sb sa) w := by
    unfold gs rho lam
    rw [← su_add, ← su_add, ← g]
    exact su_congr fun s => wB_one ⟨gb sb v, gb_lt sb v⟩ ⟨ga sa s, h.ga_lt s⟩ ⟨off D sb sa v s, off_lt D sb sa v s⟩ ⟨off D sb sa w s, off_lt D sb sa w s⟩
  have k := word_sum_any hm hm2 (WB D sb sa v w) (fun s => pl_lt _ _) (by decide : 1 < 3)
  rw [e] at k
  unfold dev
  have e2 : rho (gb sb) (ga sa) (off D sb sa) v + gs (ga sa) (pl (gb sb v) 1) + lam (gb sb) (ga sa) (off D sb sa) w - a =
    gs (ga sa) (pl (gb sb v) 1) - a + rho (gb sb) (ga sa) (off D sb sa) v + lam (gb sb) (ga sa) (off D sb sa) w := by omega
  rw [e2] at k
  exact k
theorem NearAny.words_a (h : NearAny L a b D sb sa) (hn : n ≤ 3 * b) (hn2 : 3 * b ≤ n + 2) :
    NA D sa * (2 * tri b (3 * b - n)) + PA b D sb sa ≤ 2 * su fun s => su fun t => bi (LA D sa s t) * su fun v => su fun w => CA D sb sa v w s t := by
  unfold NA PA
  rw [← su_smul', ← su_add, ← su_smul]
  refine su_le fun s => ?_
  rw [← su_smul', ← su_add, ← su_smul]
  refine su_le fun t => ?_
  rw [← Int.mul_add, Int.mul_left_comm 2 (bi (LA D sa s t))]
  refine bi_mul_le fun r => ?_
  have g := (ord_a h.ra).grp s t r
  have e : gs (WA D sb sa s t) 2 = sig (gb sb) (ga sa) (off D sb sa) t + gs (gb sb) (pl (ga sa s) 2) + mu (gb sb) (ga sa) (off D sb sa) s := by
    unfold gs sig mu
    rw [← su_add, ← su_add, ← g]
    exact su_congr fun v => wA_two ⟨ga sa s, h.ga_lt s⟩ ⟨gb sb v, gb_lt sb v⟩ ⟨off D sb sa v s, off_lt D sb sa v s⟩ ⟨off D sb sa v t, off_lt D sb sa v t⟩
  have k := word_sum_any hn hn2 (WA D sb sa s t) (fun s => pl_lt _ _) (by decide : 2 < 3)
  rw [e] at k
  unfold dev
  have e2 : sig (gb sb) (ga sa) (off D sb sa) t + gs (gb sb) (pl (ga sa s) 2) + mu (gb sb) (ga sa) (off D sb sa) s - b =
    gs (gb sb) (pl (ga sa s) 2) - b + mu (gb sb) (ga sa) (off D sb sa) s + sig (gb sb) (ga sa) (off D sb sa) t := by omega
  rw [e2] at k
  exact k

/-! ## Pairs in the same group -/
theorem gain_any {n b : Nat} {J : Fin n → Nat} {R : Fin n → Fin n → Bool} (o : Ord J R) (hJ : ∀ w, J w < 3) (hb : 100 ≤ b) (hs : ∀ j, j < 3 → 999 * (b : Int) ≤ 1000 * gs J j) (F : Nat → Int) (z : Int) (φ : Nat → Nat)
    (hφ : (φ 0 = 1 ∧ φ 1 = 2 ∧ φ 2 = 0) ∨ (φ 0 = 2 ∧ φ 1 = 0 ∧ φ 2 = 1)) (hz : z = F 0 + F 1 + F 2) :
    (b : Int) * z * (b * z) ≤ 3 * su fun v => su fun w => bi (R v w) * (3 * (F (φ (J v)) * F (φ (J v)))) := by
  have k := o.pairs hJ fun j => 3 * (F (φ j) * F (φ j))
  have g := fun j (hj : j < 3) => weigh (mul_self_nonneg (F (φ j))) (group_square (by omega : (100 : Int) ≤ b) (hs j hj))
  have g0 := g 0 (by decide)
  have g1 := g 1 (by decide)
  have g2 := g 2 (by decide)
  have s := Int.mul_le_mul_of_nonneg_left (sq3 (F 0) (F 1) (F 2)) (mul_self_nonneg (b : Int))
  rw [hz]
  rcases hφ with ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ <;> rw [e0] at g0 <;> rw [e1] at g1 <;> rw [e2] at g2 <;> simp only [e0, e1, e2] at k <;> grind
theorem NearAny.gain_b (h : NearAny L a b D sb sa) (hL : 1000 ≤ L) (hb : 100 ≤ b) :
    (b : Int) * excess (ga sa) a * (b * excess (ga sa) a) ≤ 3 * su fun v => su fun w => bi (LB D sb v w) * (3 * (pos (dev (ga sa) a (pl (gb sb v) 1)) * pos (dev (ga sa) a (pl (gb sb v) 1)))) :=
  gain_any (ord_b h.rb) (gb_lt sb) hb (fun _ hj => (h.sb_int hL hj).1) (fun i => pos (dev (ga sa) a i)) _ (fun j => pl j 1) (Or.inl ⟨rfl, rfl, rfl⟩) rfl
theorem NearAny.gain_a (h : NearAny L a b D sb sa) (hL : 1000 ≤ L) (ha : 100 ≤ a) :
    (a : Int) * excess (gb sb) b * (a * excess (gb sb) b) ≤ 3 * su fun s => su fun t => bi (LA D sa s t) * (3 * (pos (dev (gb sb) b (pl (ga sa s) 2)) * pos (dev (gb sb) b (pl (ga sa s) 2)))) :=
  gain_any (ord_a h.ra) h.ga_lt ha (fun _ hj => (h.sa_int hL hj).1) (fun i => pos (dev (gb sb) b i)) _ (fun j => pl j 2) (Or.inr ⟨rfl, rfl, rfl⟩) rfl
end

/-- the squares of the deviations -/
def sqd {n : Nat} (J : Fin n → Nat) (b : Nat) : Int := dev J b 0 * dev J b 0 + dev J b 1 * dev J b 1 + dev J b 2 * dev J b 2
/-- number of pairs of vertices in the same group -/
theorem pairs_eq {n b : Nat} {J : Fin n → Nat} {R : Fin n → Fin n → Bool} (o : Ord J R) (hJ : ∀ w, J w < 3) :
    2 * (su fun v => su fun w => bi (R v w)) = tri b (3 * b - n) + (sqd J b - (3 * b - n)) := by
  have k := o.pairs hJ fun _ => 1
  rw [su_congr fun v => su_congr fun w => Int.mul_one (bi (R v w))] at k
  have s := size_sum hJ
  rw [k]
  unfold sqd dev tri
  have e : gs J 0 = n - gs J 1 - gs J 2 := by omega
  rw [e]; grind
theorem sqd_le {n b : Nat} {J : Fin n → Nat} (hJ : ∀ w, J w < 3) (hn : n ≤ 3 * b) : 0 ≤ sqd J b - (3 * b - n) ∧ sqd J b ≤ 3 * ((excess J b + (3 * b - n)) * (excess J b + (3 * b - n))) := by
  have e := fun j (hj : j < 3) => dev_le hJ hn hj
  have f := fun j (hj : j < 3) => sq_le (x := dev J b j) (y := excess J b + (3 * b - n)) ⟨(e j hj).1, by have := (e j hj).2; omega⟩
  have f0 := f 0 (by decide)
  have f1 := f 1 (by decide)
  have f2 := f 2 (by decide)
  have g : ∀ x : Int, -x ≤ x * x := by
    intro x
    rcases (by omega : 0 ≤ x ∨ x ≤ -1) with r | r
    · have := mul_self_nonneg x; omega
    · have := Int.mul_nonneg (by omega : 0 ≤ -x) (by omega : 0 ≤ -x - 1); grind
  have g0 := g (dev J b 0)
  have g1 := g (dev J b 1)
  have g2 := g (dev J b 2)
  have s := dev_sum hJ b
  unfold sqd; omega
end BookCrossing.Stable
