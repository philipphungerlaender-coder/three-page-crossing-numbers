import BookCrossing.Exact.Total
/-!
# Pairs of vertices whose words cannot be balanced

If two vertices are missing in a group, many pairs of vertices of the other part cost at least one additional crossing, unless they have wrong edges to neighbouring groups.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

theorem wB_zero : ∀ (j i g g' : Fin 3), bi (Nat.beq (wB j.val i.val g.val g'.val) 0) = bi (Nat.beq i.val j.val) - bi (Nat.beq i.val j.val && !Nat.beq g.val 0) + bi (Nat.beq i.val (pl j.val 2) && Nat.beq g'.val 1) := by decide +kernel
theorem wB_two : ∀ (j i g g' : Fin 3), bi (Nat.beq (wB j.val i.val g.val g'.val) 2) = bi (Nat.beq i.val (pl j.val 2)) - bi (Nat.beq i.val (pl j.val 2) && !Nat.beq g'.val 0) + bi (Nat.beq i.val j.val && Nat.beq g.val 2) := by decide +kernel
theorem wA_zero : ∀ (i j g g' : Fin 3), bi (Nat.beq (wA i.val j.val g.val g'.val) 0) = bi (Nat.beq j.val i.val) - bi (Nat.beq j.val i.val && !Nat.beq g'.val 0) + bi (Nat.beq j.val (pl i.val 1) && Nat.beq g.val 2) := by decide +kernel
theorem wA_one : ∀ (i j g g' : Fin 3), bi (Nat.beq (wA i.val j.val g.val g'.val) 1) = bi (Nat.beq j.val (pl i.val 1)) - bi (Nat.beq j.val (pl i.val 1) && !Nat.beq g.val 0) + bi (Nat.beq j.val i.val && Nat.beq g'.val 1) := by decide +kernel
theorem two_pages (p : Bool) (f : Fin 3) : bi (p && !Nat.beq f.val 0) = bi (p && Nat.beq f.val 1) + bi (p && Nat.beq f.val 2) := by revert f; cases p <;> decide

section
variable {n m : Nat} (J : Fin n → Nat) (I : Fin m → Nat) (f : Fin n → Fin m → Nat)
/-! numbers of wrong edges to the neighbouring groups with the page that is not counted by `rho`, `lam`, `mu` and `sig` -/
def rho' (v : Fin n) : Int := su fun t => bi (Nat.beq (I t) (J v) && Nat.beq (f v t) 2)
def lam' (v : Fin n) : Int := su fun t => bi (Nat.beq (I t) (pl (J v) 2) && Nat.beq (f v t) 1)
def mu' (t : Fin m) : Int := su fun w => bi (Nat.beq (J w) (pl (I t) 1) && Nat.beq (f w t) 2)
def sig' (t : Fin m) : Int := su fun w => bi (Nat.beq (J w) (I t) && Nat.beq (f w t) 1)
variable {J I f}
theorem xr_eq (hf : ∀ v s, f v s < 3) (v : Fin n) : xr J I f v = rho J I f v + rho' J I f v := by
  unfold xr rho rho'; rw [← su_add]; exact su_congr fun t => two_pages _ ⟨f v t, hf v t⟩
theorem xl_eq (hf : ∀ v s, f v s < 3) (v : Fin n) : xl J I f v = lam' J I f v + lam J I f v := by
  unfold xl lam lam'; rw [← su_add]; exact su_congr fun t => two_pages _ ⟨f v t, hf v t⟩
theorem yr_eq (hf : ∀ v s, f v s < 3) (t : Fin m) : yr J I f t = mu J I f t + mu' J I f t := by
  unfold yr mu mu'; rw [← su_add]; exact su_congr fun v => two_pages _ ⟨f v t, hf v t⟩
theorem yl_eq (hf : ∀ v s, f v s < 3) (t : Fin m) : yl J I f t = sig' J I f t + sig J I f t := by
  unfold yl sig sig'; rw [← su_add]; exact su_congr fun v => two_pages _ ⟨f v t, hf v t⟩
theorem edges_b (v : Fin n) : 0 ≤ rho J I f v ∧ 0 ≤ rho' J I f v ∧ 0 ≤ lam J I f v ∧ 0 ≤ lam' J I f v :=
  ⟨su_nonneg fun _ => bi_nonneg _, su_nonneg fun _ => bi_nonneg _, su_nonneg fun _ => bi_nonneg _, su_nonneg fun _ => bi_nonneg _⟩
theorem edges_a (t : Fin m) : 0 ≤ mu J I f t ∧ 0 ≤ mu' J I f t ∧ 0 ≤ sig J I f t ∧ 0 ≤ sig' J I f t :=
  ⟨su_nonneg fun _ => bi_nonneg _, su_nonneg fun _ => bi_nonneg _, su_nonneg fun _ => bi_nonneg _, su_nonneg fun _ => bi_nonneg _⟩
end

section
variable {m n L a b : Nat} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat}
/-- how often the letters occur in the word of the pair `v, w` -/
theorem letters_b (ga_lt : ∀ s, ga sa s < 3) (ob : Ord (gb sb) (LB D sb)) {v w : Fin n} (r : LB D sb v w = true) :
    gs (WB D sb sa v w) 0 = gs (ga sa) (gb sb v) - xr (gb sb) (ga sa) (off D sb sa) v + lam' (gb sb) (ga sa) (off D sb sa) w ∧
    gs (WB D sb sa v w) 1 = rho (gb sb) (ga sa) (off D sb sa) v + gs (ga sa) (pl (gb sb v) 1) + lam (gb sb) (ga sa) (off D sb sa) w ∧
    gs (WB D sb sa v w) 2 = gs (ga sa) (pl (gb sb v) 2) - xl (gb sb) (ga sa) (off D sb sa) w + rho' (gb sb) (ga sa) (off D sb sa) v := by
  have g := ob.grp v w r
  refine ⟨?_, ?_, ?_⟩
  · unfold gs xr lam'
    rw [← su_sub, ← su_add, ← g]
    exact su_congr fun s => wB_zero ⟨gb sb v, gb_lt sb v⟩ ⟨ga sa s, ga_lt s⟩ ⟨off D sb sa v s, off_lt D sb sa v s⟩ ⟨off D sb sa w s, off_lt D sb sa w s⟩
  · unfold gs rho lam
    rw [← su_add, ← su_add, ← g]
    exact su_congr fun s => wB_one ⟨gb sb v, gb_lt sb v⟩ ⟨ga sa s, ga_lt s⟩ ⟨off D sb sa v s, off_lt D sb sa v s⟩ ⟨off D sb sa w s, off_lt D sb sa w s⟩
  · unfold gs xl rho'
    rw [← su_sub, ← su_add, ← g]
    exact su_congr fun s => wB_two ⟨gb sb v, gb_lt sb v⟩ ⟨ga sa s, ga_lt s⟩ ⟨off D sb sa v s, off_lt D sb sa v s⟩ ⟨off D sb sa w s, off_lt D sb sa w s⟩
theorem letters_a (ga_lt : ∀ s, ga sa s < 3) (oa : Ord (ga sa) (LA D sa)) {s t : Fin m} (r : LA D sa s t = true) :
    gs (WA D sb sa s t) 0 = gs (gb sb) (ga sa s) - yl (gb sb) (ga sa) (off D sb sa) t + mu' (gb sb) (ga sa) (off D sb sa) s ∧
    gs (WA D sb sa s t) 1 = gs (gb sb) (pl (ga sa s) 1) - yr (gb sb) (ga sa) (off D sb sa) s + sig' (gb sb) (ga sa) (off D sb sa) t ∧
    gs (WA D sb sa s t) 2 = sig (gb sb) (ga sa) (off D sb sa) t + gs (gb sb) (pl (ga sa s) 2) + mu (gb sb) (ga sa) (off D sb sa) s := by
  have g := oa.grp s t r
  refine ⟨?_, ?_, ?_⟩
  · unfold gs yl mu'
    rw [← su_sub, ← su_add, ← g]
    exact su_congr fun v => wA_zero ⟨ga sa s, ga_lt s⟩ ⟨gb sb v, gb_lt sb v⟩ ⟨off D sb sa v s, off_lt D sb sa v s⟩ ⟨off D sb sa v t, off_lt D sb sa v t⟩
  · unfold gs yr sig'
    rw [← su_sub, ← su_add, ← g]
    exact su_congr fun v => wA_one ⟨ga sa s, ga_lt s⟩ ⟨gb sb v, gb_lt sb v⟩ ⟨off D sb sa v s, off_lt D sb sa v s⟩ ⟨off D sb sa v t, off_lt D sb sa v t⟩
  · unfold gs sig mu
    rw [← su_add, ← su_add, ← g]
    exact su_congr fun v => wA_two ⟨ga sa s, ga_lt s⟩ ⟨gb sb v, gb_lt sb v⟩ ⟨off D sb sa v s, off_lt D sb sa v s⟩ ⟨off D sb sa v t, off_lt D sb sa v t⟩

/-- two vertices are missing in the opposite group, and there are no wrong edges that fill the gap -/
theorem cost_two {E F : Int} (hE : 0 ≤ E) (hF : 0 ≤ F) : 4 ≤ cost 2 0 0 E F := by
  unfold cost
  rw [show pos (0 - 2) = 0 from rfl, show pos (2 - 0) = 2 from rfl]; omega

/-- **When a pair `v, w` of the second part costs something**: two vertices are missing in the right neighbour, the left neighbour or the opposite group, and the wrong edges do not make up for them. -/
theorem Close.kb_four (h : Close L a b D sb sa) (hX : excess (ga sa) a = 0) {v w : Fin n} (r : LB D sb v w = true)
    (k : (dev (ga sa) a (gb sb v) = -2 ∧ lam' (gb sb) (ga sa) (off D sb sa) w = 0) ∨ (dev (ga sa) a (pl (gb sb v) 2) = -2 ∧ rho' (gb sb) (ga sa) (off D sb sa) v = 0) ∨
      (dev (ga sa) a (pl (gb sb v) 1) = -2 ∧ rho (gb sb) (ga sa) (off D sb sa) v = 0 ∧ lam (gb sb) (ga sa) (off D sb sa) w = 0)) : 4 ≤ KB a D sb sa v w := by
  obtain ⟨g0, _, g2⟩ := letters_b h.ga_lt (ord_b h.rb) r
  have xe := xr_eq (off_lt D sb sa) (J := gb sb) (I := ga sa) v
  have ye := xl_eq (off_lt D sb sa) (J := gb sb) (I := ga sa) w
  have ev := edges_b (J := gb sb) (I := ga sa) (f := off D sb sa) v
  have ew := edges_b (J := gb sb) (I := ga sa) (f := off D sb sa) w
  have t0 := dev_neg hX (pl_lt (gb sb v) 1)
  have E0 := eb_nonneg (OL (gb sb) (ga sa) (off D sb sa)) v
  have F0 := eb_nonneg (OR (gb sb) (ga sa) (off D sb sa)) w
  have c0 := cost_nonneg (t := -dev (ga sa) a (pl (gb sb v) 1)) (by omega) ev.1 ew.2.2.1 E0 F0
  have o0 := others_nonneg a (gs (WB D sb sa v w) 0) (gs (WB D sb sa v w) 2)
  unfold KB
  rcases k with ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2, k3⟩
  · have := others_four (a := a) (g' := gs (WB D sb sa v w) 2) (Or.inl (by unfold dev at k1; omega : gs (WB D sb sa v w) 0 ≤ a - 2)); omega
  · have := others_four (a := a) (g := gs (WB D sb sa v w) 0) (Or.inr (by unfold dev at k1; omega : gs (WB D sb sa v w) 2 ≤ a - 2)); omega
  · rw [k1, k2, k3]
    have := cost_two E0 F0
    rw [show (- -2 : Int) = 2 from rfl]; omega
/-- **When a pair `s, t` of the first part costs something.** -/
theorem Close.ka_four (h : Close L a b D sb sa) (hY : excess (gb sb) b = 0) {s t : Fin m} (r : LA D sa s t = true)
    (k : (dev (gb sb) b (ga sa s) = -2 ∧ mu' (gb sb) (ga sa) (off D sb sa) s = 0) ∨ (dev (gb sb) b (pl (ga sa s) 1) = -2 ∧ sig' (gb sb) (ga sa) (off D sb sa) t = 0) ∨
      (dev (gb sb) b (pl (ga sa s) 2) = -2 ∧ mu (gb sb) (ga sa) (off D sb sa) s = 0 ∧ sig (gb sb) (ga sa) (off D sb sa) t = 0)) : 4 ≤ KA b D sb sa s t := by
  obtain ⟨g0, g1, _⟩ := letters_a (sb := sb) h.ga_lt (ord_a h.ra) r
  have xe := yr_eq (off_lt D sb sa) (J := gb sb) (I := ga sa) s
  have ye := yl_eq (off_lt D sb sa) (J := gb sb) (I := ga sa) t
  have ev := edges_a (J := gb sb) (I := ga sa) (f := off D sb sa) s
  have ew := edges_a (J := gb sb) (I := ga sa) (f := off D sb sa) t
  have t0 := dev_neg hY (pl_lt (ga sa s) 2)
  have E0 := ea_nonneg (OL (gb sb) (ga sa) (off D sb sa)) s
  have F0 := ea_nonneg (OR (gb sb) (ga sa) (off D sb sa)) t
  have c0 := cost_nonneg (t := -dev (gb sb) b (pl (ga sa s) 2)) (by omega) ev.1 ew.2.2.1 E0 F0
  have o0 := others_nonneg b (gs (WA D sb sa s t) 0) (gs (WA D sb sa s t) 1)
  unfold KA
  rcases k with ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2, k3⟩
  · have := others_four (a := b) (g' := gs (WA D sb sa s t) 1) (Or.inl (by unfold dev at k1; omega : gs (WA D sb sa s t) 0 ≤ b - 2)); omega
  · have := others_four (a := b) (g := gs (WA D sb sa s t) 0) (Or.inr (by unfold dev at k1; omega : gs (WA D sb sa s t) 1 ≤ b - 2)); omega
  · rw [k1, k2, k3]
    have := cost_two E0 F0
    rw [show (- -2 : Int) = 2 from rfl]; omega
end
end BookCrossing.Stable
