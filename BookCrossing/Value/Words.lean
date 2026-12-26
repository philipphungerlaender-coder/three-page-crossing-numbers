import BookCrossing.Any.Final
import BookCrossing.Value.Collect
/-!
# Exact lower bounds for words

If the letter that is fixed on the opposite group occurs `x` times more often than in a balanced word, there are at least `x (x + 1) / 2` pairs more with the same letter.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

theorem le_sq {x : Int} (h : 0 ≤ x) : x ≤ x * x := by
  rcases (by omega : x = 0 ∨ 1 ≤ x) with r | r
  · rw [r]; decide
  · have := Int.mul_nonneg h (by omega : 0 ≤ x - 1); grind

theorem three_T {a d u v w : Int} (hd : d = 0 ∨ d = 1 ∨ d = 2) (h : u + v + w = 3 * a - d) : tri a d + (pos (u - a) * pos (u - a) + pos (u - a)) ≤ u * u + v * v + w * w - (3 * a - d) := by
  rcases Int.le_total (u - a) 0 with r | r
  · have := three_squares hd h
    rw [pos_of_neg r] at this ⊢; omega
  · rw [pos_of_nonneg r]
    have p1 := mul_self_nonneg (v - w)
    have p2 : v ≠ w → 1 ≤ (v - w) * (v - w) := by
      intro g
      rcases (by omega : 1 ≤ v - w ∨ 1 ≤ w - v) with r | r
      · have := Int.mul_nonneg (by omega : 0 ≤ v - w - 1) (by omega : 0 ≤ v - w); grind
      · have := Int.mul_nonneg (by omega : 0 ≤ w - v - 1) (by omega : 0 ≤ w - v); grind
    obtain ⟨e, rfl⟩ : ∃ e, u = a + e := ⟨u - a, by omega⟩
    rw [(by omega : a + e - a = e)] at r ⊢
    have id : 2 * ((a + e) * (a + e) + v * v + w * w - (3 * a - d)) = 2 * tri a d + 3 * (e * e) + 2 * (d * e) + d * d - 2 * d + (v - w) * (v - w) := by
      have g : v = 2 * a - d - e - w := by omega
      unfold tri; rw [g]; grind
    have s := le_sq r
    rcases hd with rfl | rfl | rfl
    · rcases (by omega : e = 0 ∨ e = 1 ∨ 2 ≤ e) with k | k | k
      · subst k; omega
      · subst k; have := p2 (by omega); omega
      · have := Int.mul_nonneg (by omega : 0 ≤ e - 2) r; grind
    · by_cases k : e = 0
      · have := p2 (by omega); subst k; omega
      · have := Int.mul_nonneg (by omega : 0 ≤ e - 1) (by omega : 0 ≤ e + 1); grind
    · grind

/-- the number of pairs with the same letter -/
theorem word_squares {m : Nat} (N : Fin m → Nat) (hN : ∀ s, N s < 3) : (su fun s => su fun t => ne s t * bi (Nat.beq (N s) (N t))) = gs N 0 * gs N 0 + gs N 1 * gs N 1 + gs N 2 * gs N 2 - m := by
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

theorem word_T {m a : Nat} (hm : m ≤ 3 * a) (hm2 : 3 * a ≤ m + 2) (N : Fin m → Nat) (hN : ∀ s, N s < 3) {x : Nat} (hx : x < 3) :
    tri a (3 * a - m) + (pos (gs N x - a) * pos (gs N x - a) + pos (gs N x - a)) ≤ su fun s => su fun t => ne s t * bi (Nat.beq (N s) (N t)) := by
  have h4 := size_sum hN
  have hd : (3 * a - m : Int) = 0 ∨ (3 * a - m : Int) = 1 ∨ (3 * a - m : Int) = 2 := by omega
  rw [word_squares N hN]
  rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2) with rfl | rfl | rfl
  · have := three_T (a := a) (u := gs N 0) (v := gs N 1) (w := gs N 2) hd (by omega); omega
  · have := three_T (a := a) (u := gs N 1) (v := gs N 0) (w := gs N 2) hd (by omega); omega
  · have := three_T (a := a) (u := gs N 2) (v := gs N 0) (w := gs N 1) hd (by omega); omega

section
variable {m n L a b : Nat} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat}
/-- the surplus of the letter in the word of the pair `v, w` -/
def XB (a : Nat) (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (v w : Fin n) : Int :=
  pos (dev (ga sa) a (pl (gb sb v) 1) + rho (gb sb) (ga sa) (off D sb sa) v + lam (gb sb) (ga sa) (off D sb sa) w)
def XA (b : Nat) (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (s t : Fin m) : Int :=
  pos (dev (gb sb) b (pl (ga sa s) 2) + mu (gb sb) (ga sa) (off D sb sa) s + sig (gb sb) (ga sa) (off D sb sa) t)

theorem wB_count (ga_lt : ∀ s, ga sa s < 3) (ob : Ord (gb sb) (LB D sb)) {v w : Fin n} (r : LB D sb v w = true) :
    gs (WB D sb sa v w) 1 = rho (gb sb) (ga sa) (off D sb sa) v + gs (ga sa) (pl (gb sb v) 1) + lam (gb sb) (ga sa) (off D sb sa) w := by
  have g := ob.grp v w r
  unfold gs rho lam
  rw [← su_add, ← su_add, ← g]
  exact su_congr fun s => wB_one ⟨gb sb v, gb_lt sb v⟩ ⟨ga sa s, ga_lt s⟩ ⟨off D sb sa v s, off_lt D sb sa v s⟩ ⟨off D sb sa w s, off_lt D sb sa w s⟩
theorem wA_count (ga_lt : ∀ s, ga sa s < 3) (oa : Ord (ga sa) (LA D sa)) {s t : Fin m} (r : LA D sa s t = true) :
    gs (WA D sb sa s t) 2 = sig (gb sb) (ga sa) (off D sb sa) t + gs (gb sb) (pl (ga sa s) 2) + mu (gb sb) (ga sa) (off D sb sa) s := by
  have g := oa.grp s t r
  unfold gs sig mu
  rw [← su_add, ← su_add, ← g]
  exact su_congr fun v => wA_two ⟨ga sa s, ga_lt s⟩ ⟨gb sb v, gb_lt sb v⟩ ⟨off D sb sa v s, off_lt D sb sa v s⟩ ⟨off D sb sa v t, off_lt D sb sa v t⟩

theorem NearAny.words_b2 (h : NearAny L a b D sb sa) (hm : m ≤ 3 * a) (hm2 : 3 * a ≤ m + 2) :
    NB D sb * tri a (3 * a - m) + (su fun v => su fun w => bi (LB D sb v w) * (XB a D sb sa v w * XB a D sb sa v w + XB a D sb sa v w)) ≤
      su fun v => su fun w => bi (LB D sb v w) * su fun s => su fun t => CB D sb sa v w s t := by
  unfold NB
  rw [← su_smul', ← su_add]
  refine su_le fun v => ?_
  rw [← su_smul', ← su_add]
  refine su_le fun w => ?_
  rw [← Int.mul_add]
  refine bi_mul_le fun r => ?_
  have k := word_T hm hm2 (WB D sb sa v w) (fun s => pl_lt _ _) (by decide : 1 < 3)
  rw [wB_count h.ga_lt (ord_b h.rb) r] at k
  have e : rho (gb sb) (ga sa) (off D sb sa) v + gs (ga sa) (pl (gb sb v) 1) + lam (gb sb) (ga sa) (off D sb sa) w - a =
    dev (ga sa) a (pl (gb sb v) 1) + rho (gb sb) (ga sa) (off D sb sa) v + lam (gb sb) (ga sa) (off D sb sa) w := by unfold dev; omega
  rw [e] at k
  exact k
theorem NearAny.words_a2 (h : NearAny L a b D sb sa) (hn : n ≤ 3 * b) (hn2 : 3 * b ≤ n + 2) :
    NA D sa * tri b (3 * b - n) + (su fun s => su fun t => bi (LA D sa s t) * (XA b D sb sa s t * XA b D sb sa s t + XA b D sb sa s t)) ≤
      su fun s => su fun t => bi (LA D sa s t) * su fun v => su fun w => CA D sb sa v w s t := by
  unfold NA
  rw [← su_smul', ← su_add]
  refine su_le fun s => ?_
  rw [← su_smul', ← su_add]
  refine su_le fun t => ?_
  rw [← Int.mul_add]
  refine bi_mul_le fun r => ?_
  have k := word_T hn hn2 (WA D sb sa s t) (fun s => pl_lt _ _) (by decide : 2 < 3)
  rw [wA_count h.ga_lt (ord_a h.ra) r] at k
  have e : sig (gb sb) (ga sa) (off D sb sa) t + gs (gb sb) (pl (ga sa s) 2) + mu (gb sb) (ga sa) (off D sb sa) s - b =
    dev (gb sb) b (pl (ga sa s) 2) + mu (gb sb) (ga sa) (off D sb sa) s + sig (gb sb) (ga sa) (off D sb sa) t := by unfold dev; omega
  rw [e] at k
  exact k
end
end BookCrossing.Stable
