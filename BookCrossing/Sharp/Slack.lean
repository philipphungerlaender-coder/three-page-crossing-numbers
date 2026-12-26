import BookCrossing.Sharp.Total
import BookCrossing.Sharp.Conflict
/-!
# Pairs of vertices whose words cannot be balanced

If two vertices are missing in a group, the words of many pairs of the other part are only balanced if these vertices have wrong edges to neighbouring groups.
Every other pair costs at least one additional crossing.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

/-- the words with all three letters -/
theorem word_all {m : Nat} (a : Nat) (N : Fin m → Nat) (hN : ∀ s, N s < 3) :
    2 * tri a (3 * a - m) + 2 * ((gs N 0 - a) * (gs N 0 - a + 1)) + 2 * ((gs N 1 - a) * (gs N 1 - a + 1)) + 2 * ((gs N 2 - a) * (gs N 2 - a + 1)) =
      2 * su fun s => su fun t => ne s t * bi (Nat.beq (N s) (N t)) := by
  rw [word_sq N hN]
  have h4 := size_sum hN
  have g : gs N 0 = m - gs N 1 - gs N 2 := by omega
  unfold tri; rw [g]; grind
theorem missing {z : Int} (h : z ≤ -2) : 2 ≤ z * (z + 1) := by
  have := Int.mul_nonneg (by omega : 0 ≤ -2 - z) (by omega : 0 ≤ 1 - z)
  grind

/-- the loss at a pair with an additional term -/
theorem pair_few_extra (x y t E F : Int) (u : Bool) (hu : u = true → x = 0 ∧ y = 0 ∧ t = 2) (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y) (hE : 0 ≤ E) (hF : 0 ≤ F) :
    4 * (E * y) + 4 * (F * x) - 4 * (E * t) - 4 * (F * t) - 2 * ((-t + x + y) * (-t + x + y + 1)) + 4 * bi u ≤
      (4 * (E * pos (y - t)) - 2 * (pos (y - t) * (pos (y - t) + 1))) + (4 * (F * pos (x - t)) - 2 * (pos (x - t) * (pos (x - t) + 1))) := by
  cases u
  · have := pair_few x y t E F ht hx hy hE hF
    rw [bi_false (p := false) rfl]; omega
  · obtain ⟨rfl, rfl, rfl⟩ := hu rfl
    rw [bi_true (p := true) rfl]
    show _ ≤ (4 * (E * pos (-2)) - 2 * (pos (-2) * (pos (-2) + 1))) + (4 * (F * pos (-2)) - 2 * (pos (-2) * (pos (-2) + 1)))
    rw [show pos (-2) = 0 from rfl]
    omega
theorem pair_sum_extra {n : Nat} {J : Fin n → Nat} {R : Fin n → Fin n → Bool} (o : Ord J R) (hJ : ∀ w, J w < 3) (t x y E F : Fin n → Int) (u : Fin n → Fin n → Bool) (hu : ∀ v w, u v w = true → x v = 0 ∧ y w = 0 ∧ t v = 2)
    (ht : ∀ v w, R v w = true → t v = t w) (ht0 : ∀ v, 0 ≤ t v)
    (hx : ∀ v, 0 ≤ x v) (hy : ∀ v, 0 ≤ y v) (hE : ∀ v, 0 ≤ E v) (hF : ∀ v, 0 ≤ F v) {C : Int} (cE : su E ≤ C) (cF : su F ≤ C) :
    4 * (su fun v => E v * su fun w => bi (R v w) * y w) + 4 * (su fun w => F w * su fun v => bi (R v w) * x v) + 4 * (su fun v => su fun w => bi (R v w) * bi (u v w)) ≤
      (su fun v => su fun w => bi (R v w) * (2 * ((-t v + x v + y w) * (-t v + x v + y w + 1)))) + 4 * (su fun v => rg R v * (E v * t v)) + 4 * (su fun w => lf R w * (F w * t w)) + 12 * ((2 * C + 1) * (C * C)) := by
  have s1 := one_side o hJ E (fun w => pos (y w - t w)) hE (fun _ => pos_nonneg _) cE
  have s2 := one_side o.rev hJ F (fun v => pos (x v - t v)) hF (fun _ => pos_nonneg _) cF
  rw [su_comm] at s1
  have e1 : (su fun v => rg R v * (E v * t v)) = su fun v => su fun w => bi (R v w) * (E v * t v) := su_congr fun v => (su_smul' _ _).symm
  have e2 : (su fun w => lf R w * (F w * t w)) = su fun v => su fun w => bi (R v w) * (F w * t w) := by
    rw [su_comm fun v w => bi (R v w) * (F w * t w)]; exact su_congr fun v => (su_smul' _ _).symm
  have e3 : (su fun v => E v * su fun w => bi (R v w) * y w) = su fun v => su fun w => bi (R v w) * (E v * y w) :=
    su_congr fun v => by rw [← su_smul]; exact su_congr fun w => Int.mul_left_comm _ _ _
  have e4 : (su fun w => F w * su fun v => bi (R v w) * x v) = su fun v => su fun w => bi (R v w) * (F w * x v) := by
    rw [su_comm fun v w => bi (R v w) * (F w * x v)]
    exact su_congr fun v => by rw [← su_smul]; exact su_congr fun w => Int.mul_left_comm _ _ _
  have k : 4 * (su fun v => su fun w => bi (R v w) * (E v * y w)) + 4 * (su fun v => su fun w => bi (R v w) * (F w * x v)) - 4 * (su fun v => su fun w => bi (R v w) * (E v * t v)) - 4 * (su fun v => su fun w => bi (R v w) * (F w * t w)) -
      (su fun v => su fun w => bi (R v w) * (2 * ((-t v + x v + y w) * (-t v + x v + y w + 1)))) + 4 * (su fun v => su fun w => bi (R v w) * bi (u v w)) ≤
      (su fun v => su fun w => bi (R v w) * (4 * (E v * pos (y w - t w)) - 2 * (pos (y w - t w) * (pos (y w - t w) + 1)))) +
      su fun v => su fun w => bi (R v w) * (4 * (F w * pos (x v - t v)) - 2 * (pos (x v - t v) * (pos (x v - t v) + 1))) := by
    rw [← su_smul, ← su_smul, ← su_smul, ← su_smul, ← su_smul, ← su_add, ← su_sub, ← su_sub, ← su_sub, ← su_add, ← su_add]
    refine su_le fun v => ?_
    rw [← su_smul, ← su_smul, ← su_smul, ← su_smul, ← su_smul, ← su_add, ← su_sub, ← su_sub, ← su_sub, ← su_add, ← su_add]
    refine su_le fun w => ?_
    have h : bi (R v w) * (4 * (E v * y w) + 4 * (F w * x v) - 4 * (E v * t v) - 4 * (F w * t w) - 2 * ((-t v + x v + y w) * (-t v + x v + y w + 1)) + 4 * bi (u v w)) ≤
        bi (R v w) * ((4 * (E v * pos (y w - t w)) - 2 * (pos (y w - t w) * (pos (y w - t w) + 1))) + (4 * (F w * pos (x v - t v)) - 2 * (pos (x v - t v) * (pos (x v - t v) + 1)))) := bi_mul_le fun r => by
      have := pair_few_extra (x v) (y w) (t w) (E v) (F w) (u v w) (fun r' => by have := hu v w r'; rw [ht v w r] at this; exact this) (ht0 w) (hx v) (hy w) (hE v) (hF w)
      rw [ht v w r]; exact this
    grind
  rw [e1, e2, e3, e4]
  omega

section
variable {n m : Nat} {J : Fin n → Nat} {I : Fin m → Nat} {f : Fin n → Fin m → Nat}
theorem rho_xr (v : Fin n) : 0 ≤ rho J I f v ∧ rho J I f v ≤ xr J I f v := ⟨su_nonneg fun _ => bi_nonneg _, su_le fun s => bi_le fun r => by
  have r := Bool.and_eq_true_iff.1 r; rw [r.1, beq_iff.1 r.2]; rfl⟩
theorem lam_xl (v : Fin n) : 0 ≤ lam J I f v ∧ lam J I f v ≤ xl J I f v := ⟨su_nonneg fun _ => bi_nonneg _, su_le fun s => bi_le fun r => by
  have r := Bool.and_eq_true_iff.1 r; rw [r.1, beq_iff.1 r.2]; rfl⟩
theorem mu_yr (t : Fin m) : 0 ≤ mu J I f t ∧ mu J I f t ≤ yr J I f t := ⟨su_nonneg fun _ => bi_nonneg _, su_le fun s => bi_le fun r => by
  have r := Bool.and_eq_true_iff.1 r; rw [r.1, beq_iff.1 r.2]; rfl⟩
theorem sig_yl (t : Fin m) : 0 ≤ sig J I f t ∧ sig J I f t ≤ yl J I f t := ⟨su_nonneg fun _ => bi_nonneg _, su_le fun s => bi_le fun r => by
  have r := Bool.and_eq_true_iff.1 r; rw [r.1, beq_iff.1 r.2]; rfl⟩
end

theorem wB_zero_le : ∀ (j i g g' : Fin 3), bi (Nat.beq (wB j.val i.val g.val g'.val) 0) ≤ bi (Nat.beq i.val j.val) + bi (Nat.beq i.val (pl j.val 2) && !Nat.beq g'.val 0) := by decide +kernel
theorem wB_two_le : ∀ (j i g g' : Fin 3), bi (Nat.beq (wB j.val i.val g.val g'.val) 2) ≤ bi (Nat.beq i.val (pl j.val 2)) + bi (Nat.beq i.val j.val && !Nat.beq g.val 0) := by decide +kernel
theorem wA_zero_le : ∀ (i j g g' : Fin 3), bi (Nat.beq (wA i.val j.val g.val g'.val) 0) ≤ bi (Nat.beq j.val i.val) + bi (Nat.beq j.val (pl i.val 1) && !Nat.beq g.val 0) := by decide +kernel
theorem wA_one_le : ∀ (i j g g' : Fin 3), bi (Nat.beq (wA i.val j.val g.val g'.val) 1) ≤ bi (Nat.beq j.val (pl i.val 1)) + bi (Nat.beq j.val i.val && !Nat.beq g'.val 0) := by decide +kernel

section
variable {m n L a b : Nat} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat}
/-- pairs `v, w` whose words are not balanced: two vertices are missing in the right neighbour, the left neighbour or the opposite group -/
def BR (a : Nat) (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (v w : Fin n) : Bool := decide (dev (ga sa) a (gb sb v) = -2) && decide (xl (gb sb) (ga sa) (off D sb sa) w = 0)
def BL (a : Nat) (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (v _w : Fin n) : Bool := decide (dev (ga sa) a (pl (gb sb v) 2) = -2) && decide (xr (gb sb) (ga sa) (off D sb sa) v = 0)
def BO (a : Nat) (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (v w : Fin n) : Bool :=
  decide (dev (ga sa) a (pl (gb sb v) 1) = -2) && (decide (xr (gb sb) (ga sa) (off D sb sa) v = 0) && decide (xl (gb sb) (ga sa) (off D sb sa) w = 0))
def AR (b : Nat) (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (s t : Fin m) : Bool := decide (dev (gb sb) b (pl (ga sa s) 1) = -2) && decide (yl (gb sb) (ga sa) (off D sb sa) t = 0)
def AL (b : Nat) (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (s _t : Fin m) : Bool := decide (dev (gb sb) b (ga sa s) = -2) && decide (yr (gb sb) (ga sa) (off D sb sa) s = 0)
def AO (b : Nat) (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (s t : Fin m) : Bool :=
  decide (dev (gb sb) b (pl (ga sa s) 2) = -2) && (decide (yr (gb sb) (ga sa) (off D sb sa) s = 0) && decide (yl (gb sb) (ga sa) (off D sb sa) t = 0))

/-- twice the number of additional crossings of a word with a missing letter -/
theorem miss_bi {z : Int} {p : Bool} (h : p = true → z ≤ -2) : 4 * bi p ≤ 2 * (z * (z + 1)) := by
  cases p
  · have := mul_succ_nonneg z; rw [bi_false rfl]; omega
  · have := missing (h rfl); rw [bi_true rfl]; omega

theorem NearAny.words_b_slack (h : NearAny L a b D sb sa) :
    NB D sb * (2 * tri a (3 * a - m)) + PBx a D sb sa + 4 * ((su fun v => su fun w => bi (LB D sb v w) * bi (BR a D sb sa v w)) + su fun v => su fun w => bi (LB D sb v w) * bi (BL a D sb sa v w)) ≤
      2 * su fun v => su fun w => bi (LB D sb v w) * su fun s => su fun t => CB D sb sa v w s t := by
  unfold NB PBx
  rw [← su_smul', ← su_add, ← su_add, ← su_smul, ← su_smul, ← su_add]
  refine su_le fun v => ?_
  rw [← su_smul', ← su_add, ← su_add, ← su_smul, ← su_smul, ← su_add]
  refine su_le fun w => ?_
  have key : bi (LB D sb v w) * (2 * tri a (3 * a - m) + 2 * ((dev (ga sa) a (pl (gb sb v) 1) + rho (gb sb) (ga sa) (off D sb sa) v + lam (gb sb) (ga sa) (off D sb sa) w) *
      (dev (ga sa) a (pl (gb sb v) 1) + rho (gb sb) (ga sa) (off D sb sa) v + lam (gb sb) (ga sa) (off D sb sa) w + 1)) + 4 * bi (BR a D sb sa v w) + 4 * bi (BL a D sb sa v w)) ≤
      bi (LB D sb v w) * (2 * su fun s => su fun t => CB D sb sa v w s t) := bi_mul_le fun r => by
    have g := (ord_b h.rb).grp v w r
    have e : gs (WB D sb sa v w) 1 = rho (gb sb) (ga sa) (off D sb sa) v + gs (ga sa) (pl (gb sb v) 1) + lam (gb sb) (ga sa) (off D sb sa) w := by
      unfold gs rho lam
      rw [← su_add, ← su_add, ← g]
      exact su_congr fun s => wB_one ⟨gb sb v, gb_lt sb v⟩ ⟨ga sa s, h.ga_lt s⟩ ⟨off D sb sa v s, off_lt D sb sa v s⟩ ⟨off D sb sa w s, off_lt D sb sa w s⟩
    have e0 : gs (WB D sb sa v w) 0 ≤ gs (ga sa) (gb sb v) + xl (gb sb) (ga sa) (off D sb sa) w := by
      unfold gs xl
      rw [← su_add, ← g]
      exact su_le fun s => wB_zero_le ⟨gb sb v, gb_lt sb v⟩ ⟨ga sa s, h.ga_lt s⟩ ⟨off D sb sa v s, off_lt D sb sa v s⟩ ⟨off D sb sa w s, off_lt D sb sa w s⟩
    have e2 : gs (WB D sb sa v w) 2 ≤ gs (ga sa) (pl (gb sb v) 2) + xr (gb sb) (ga sa) (off D sb sa) v := by
      unfold gs xr
      rw [← su_add]
      exact su_le fun s => wB_two_le ⟨gb sb v, gb_lt sb v⟩ ⟨ga sa s, h.ga_lt s⟩ ⟨off D sb sa v s, off_lt D sb sa v s⟩ ⟨off D sb sa w s, off_lt D sb sa w s⟩
    have k := word_all a (WB D sb sa v w) (fun s => pl_lt _ _)
    have m1 : 4 * bi (BR a D sb sa v w) ≤ 2 * ((gs (WB D sb sa v w) 0 - a) * (gs (WB D sb sa v w) 0 - a + 1)) := miss_bi fun r => by
      have r := Bool.and_eq_true_iff.1 r
      have r1 := of_decide_eq_true r.1
      have r2 := of_decide_eq_true r.2
      unfold dev at r1; omega
    have m2 : 4 * bi (BL a D sb sa v w) ≤ 2 * ((gs (WB D sb sa v w) 2 - a) * (gs (WB D sb sa v w) 2 - a + 1)) := miss_bi fun r => by
      have r := Bool.and_eq_true_iff.1 r
      have r1 := of_decide_eq_true r.1
      have r2 := of_decide_eq_true r.2
      unfold dev at r1; omega
    rw [show gs (WB D sb sa v w) 1 - (a : Int) = dev (ga sa) a (pl (gb sb v) 1) + rho (gb sb) (ga sa) (off D sb sa) v + lam (gb sb) (ga sa) (off D sb sa) w by rw [e]; unfold dev; omega] at k
    have k' : (su fun s => su fun t => CB D sb sa v w s t) = su fun s => su fun t => ne s t * bi (Nat.beq (WB D sb sa v w s) (WB D sb sa v w t)) := rfl
    rw [k']; omega
  grind

theorem NearAny.words_a_slack (h : NearAny L a b D sb sa) :
    NA D sa * (2 * tri b (3 * b - n)) + PAx b D sb sa + 4 * ((su fun s => su fun t => bi (LA D sa s t) * bi (AR b D sb sa s t)) + su fun s => su fun t => bi (LA D sa s t) * bi (AL b D sb sa s t)) ≤
      2 * su fun s => su fun t => bi (LA D sa s t) * su fun v => su fun w => CA D sb sa v w s t := by
  unfold NA PAx
  rw [← su_smul', ← su_add, ← su_add, ← su_smul, ← su_smul, ← su_add]
  refine su_le fun s => ?_
  rw [← su_smul', ← su_add, ← su_add, ← su_smul, ← su_smul, ← su_add]
  refine su_le fun t => ?_
  have key : bi (LA D sa s t) * (2 * tri b (3 * b - n) + 2 * ((dev (gb sb) b (pl (ga sa s) 2) + mu (gb sb) (ga sa) (off D sb sa) s + sig (gb sb) (ga sa) (off D sb sa) t) *
      (dev (gb sb) b (pl (ga sa s) 2) + mu (gb sb) (ga sa) (off D sb sa) s + sig (gb sb) (ga sa) (off D sb sa) t + 1)) + 4 * bi (AR b D sb sa s t) + 4 * bi (AL b D sb sa s t)) ≤
      bi (LA D sa s t) * (2 * su fun v => su fun w => CA D sb sa v w s t) := bi_mul_le fun r => by
    have g := (ord_a h.ra).grp s t r
    have e : gs (WA D sb sa s t) 2 = sig (gb sb) (ga sa) (off D sb sa) t + gs (gb sb) (pl (ga sa s) 2) + mu (gb sb) (ga sa) (off D sb sa) s := by
      unfold gs sig mu
      rw [← su_add, ← su_add, ← g]
      exact su_congr fun v => wA_two ⟨ga sa s, h.ga_lt s⟩ ⟨gb sb v, gb_lt sb v⟩ ⟨off D sb sa v s, off_lt D sb sa v s⟩ ⟨off D sb sa v t, off_lt D sb sa v t⟩
    have e0 : gs (WA D sb sa s t) 0 ≤ gs (gb sb) (ga sa s) + yr (gb sb) (ga sa) (off D sb sa) s := by
      unfold gs yr
      rw [← su_add]
      exact su_le fun v => wA_zero_le ⟨ga sa s, h.ga_lt s⟩ ⟨gb sb v, gb_lt sb v⟩ ⟨off D sb sa v s, off_lt D sb sa v s⟩ ⟨off D sb sa v t, off_lt D sb sa v t⟩
    have e2 : gs (WA D sb sa s t) 1 ≤ gs (gb sb) (pl (ga sa s) 1) + yl (gb sb) (ga sa) (off D sb sa) t := by
      unfold gs yl
      rw [← su_add, ← g]
      exact su_le fun v => wA_one_le ⟨ga sa s, h.ga_lt s⟩ ⟨gb sb v, gb_lt sb v⟩ ⟨off D sb sa v s, off_lt D sb sa v s⟩ ⟨off D sb sa v t, off_lt D sb sa v t⟩
    have k := word_all b (WA D sb sa s t) (fun s => pl_lt _ _)
    have m1 : 4 * bi (AL b D sb sa s t) ≤ 2 * ((gs (WA D sb sa s t) 0 - b) * (gs (WA D sb sa s t) 0 - b + 1)) := miss_bi fun r => by
      have r := Bool.and_eq_true_iff.1 r
      have r1 := of_decide_eq_true r.1
      have r2 := of_decide_eq_true r.2
      unfold dev at r1; omega
    have m2 : 4 * bi (AR b D sb sa s t) ≤ 2 * ((gs (WA D sb sa s t) 1 - b) * (gs (WA D sb sa s t) 1 - b + 1)) := miss_bi fun r => by
      have r := Bool.and_eq_true_iff.1 r
      have r1 := of_decide_eq_true r.1
      have r2 := of_decide_eq_true r.2
      unfold dev at r1; omega
    rw [show gs (WA D sb sa s t) 2 - (b : Int) = dev (gb sb) b (pl (ga sa s) 2) + mu (gb sb) (ga sa) (off D sb sa) s + sig (gb sb) (ga sa) (off D sb sa) t by rw [e]; unfold dev; omega] at k
    have k' : (su fun v => su fun w => CA D sb sa v w s t) = su fun v => su fun w => ne v w * bi (Nat.beq (WA D sb sa s t v) (WA D sb sa s t w)) := rfl
    rw [k']; omega
  grind
end
end BookCrossing.Stable
