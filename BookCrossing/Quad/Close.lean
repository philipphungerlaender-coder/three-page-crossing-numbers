import BookCrossing.Quad.Edges
/-!
# Drawings close to the construction: groups and wrong edges, as inequalities for integers
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

theorem size_int {L g a : Nat} (hL : 1000 ≤ L) (h1 : L * g ≤ L * a + a) (h2 : L * a ≤ L * g + a) : 999 * (a : Int) ≤ 1000 * g ∧ 1000 * (g : Int) ≤ 1001 * a := by
  rcases Nat.le_total g a with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have h3 : 1000 * d ≤ L * d := Nat.mul_le_mul_right d hL
    rw [Nat.mul_add] at h2; omega
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have h3 : 1000 * d ≤ L * d := Nat.mul_le_mul_right d hL
    rw [Nat.mul_add] at h1; omega
/-- `L * x ≤ y` for natural numbers, as integers -/
theorem small_int {L y : Nat} (x : Nat) {X : Int} (hx : (x : Int) = X) (h : L * x ≤ y) : (L : Int) * X ≤ y := by rw [← hx]; exact_mod_cast h
theorem small_1000 {L y X : Int} (hL : 1000 ≤ L) (h0 : 0 ≤ X) (h : L * X ≤ y) : 1000 * X ≤ y :=
  Int.le_trans (Int.mul_le_mul_of_nonneg_right hL h0) h
theorem hundredth {L : Nat} (hL : 1000 ≤ L) {X A l : Int} (hA : 0 ≤ A) (hl : 0 ≤ l) (h : 0 ≤ X ∧ (L : Int) * X ≤ 2 * A * l) : 100 * X ≤ A * l := by
  have h1 := small_1000 (by omega) h.1 h.2
  have h2 := Int.mul_nonneg hA hl
  have h3 : 2 * A * l = 2 * (A * l) := Int.mul_assoc _ _ _
  omega
/-- few wrong edges to the neighbours of the vertices on one side -/
theorem before_small {L X A l s : Int} (hL : 0 < L) (hl : 0 ≤ l) (h : L * X ≤ 2 * A * l) (hs : 4 * A ≤ s * L) : 2 * X ≤ s * l := by
  refine Int.le_of_mul_le_mul_left (a := L) ?_ hL
  have := Int.mul_le_mul_of_nonneg_right hs hl
  grind

section
variable {m n L a b : Nat} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat}
theorem Close.ga_lt (h : Close L a b D sb sa) (s : Fin m) : ga sa s < 3 := by
  unfold ga; have := h.ra s; omega
theorem Close.sa_int (h : Close L a b D sb sa) (hL : 1000 ≤ L) {i : Nat} (hi : i < 3) : 999 * (a : Int) ≤ 1000 * gs (ga sa) i ∧ 1000 * gs (ga sa) i ≤ 1001 * a := by
  rw [← gs_count]; exact size_int hL (h.sizea i hi).1 (h.sizea i hi).2
theorem Close.sb_int (h : Close L a b D sb sa) (hL : 1000 ≤ L) {i : Nat} (hi : i < 3) : 999 * (b : Int) ≤ 1000 * gs (gb sb) i ∧ 1000 * gs (gb sb) i ≤ 1001 * b := by
  rw [← gs_count]; exact size_int hL (h.sizeb i hi).1 (h.sizeb i hi).2
theorem Close.sb_L (h : Close L a b D sb sa) (q : Fin n) : (L : Int) * b ≤ L * gs (gb sb) (gb sb q) + b := by
  have := (h.sizeb _ (gb_lt sb q)).2
  rw [← gs_count]; exact_mod_cast this
theorem Close.sa_L (h : Close L a b D sb sa) (p : Fin m) : (L : Int) * a ≤ L * gs (ga sa) (ga sa p) + a := by
  have := (h.sizea _ (h.ga_lt p)).2
  rw [← gs_count]; exact_mod_cast this
theorem Close.up_a (h : Close L a b D sb sa) (hL : 1000 ≤ L) : 0 ≤ excess (ga sa) a ∧ 100 * excess (ga sa) a ≤ a := ⟨excess_nonneg _ _, excess_small fun _ hj => (h.sa_int hL hj).2⟩
theorem Close.up_b (h : Close L a b D sb sa) (hL : 1000 ≤ L) : 0 ≤ excess (gb sb) b ∧ 100 * excess (gb sb) b ≤ b := ⟨excess_nonneg _ _, excess_small fun _ hj => (h.sb_int hL hj).2⟩

/-! ## Wrong edges and pairs in the wrong order at one vertex -/
/-- wrong pages at a vertex, as sums -/
theorem Close.opp_b (h : Close L a b D sb sa) (v : Fin n) : (L : Int) * (su fun s => bi (Nat.beq (ga sa s) (pl (gb sb v) 1) && !Nat.beq (off D sb sa v s) 0)) ≤ a :=
  small_int _ (count_su _ _ fun s => by rw [Bool.and_eq_true, beq_iff, not_beq_iff]; rfl) (h.oppb v)
theorem Close.opp_a (h : Close L a b D sb sa) (s : Fin m) : (L : Int) * (su fun v => bi (Nat.beq (ga sa s) (pl (gb sb v) 1) && !Nat.beq (off D sb sa v s) 0)) ≤ b :=
  small_int _ (count_su _ _ fun v => by rw [Bool.and_eq_true, beq_iff, not_beq_iff]; rfl) (h.oppa s)
theorem Close.right_b (h : Close L a b D sb sa) (v : Fin n) (g : (b : Int) ≤ 8 * rg (LB D sb) v) : (L : Int) * xr (gb sb) (ga sa) (off D sb sa) v ≤ a :=
  small_int _ (count_su _ _ fun s => by rw [Bool.and_eq_true, beq_iff, not_beq_iff]) (h.rightb v (by
    have := count_su (fun w => lb D sb v w) (fun w => LB D sb v w) fun w => LB_iff v w
    unfold rg at g; omega))
theorem Close.left_b (h : Close L a b D sb sa) (v : Fin n) (g : (b : Int) ≤ 8 * lf (LB D sb) v) : (L : Int) * xl (gb sb) (ga sa) (off D sb sa) v ≤ a :=
  small_int _ (count_su _ _ fun s => by rw [Bool.and_eq_true, beq_iff, not_beq_iff]; rfl) (h.leftb v (by
    have := count_su (fun w => lb D sb w v) (fun w => LB D sb w v) fun w => LB_iff w v
    unfold lf at g; omega))
theorem Close.right_a (h : Close L a b D sb sa) (s : Fin m) (g : (a : Int) ≤ 8 * rg (LA D sa) s) : (L : Int) * yr (gb sb) (ga sa) (off D sb sa) s ≤ b :=
  small_int _ (count_su _ _ fun v => by rw [Bool.and_eq_true, beq_iff, not_beq_iff]; rfl) (h.righta s (by
    have := count_su (fun t => la D sa s t) (fun t => LA D sa s t) fun t => LA_iff s t
    unfold rg at g; omega))
theorem Close.left_a (h : Close L a b D sb sa) (s : Fin m) (g : (a : Int) ≤ 8 * lf (LA D sa) s) : (L : Int) * yl (gb sb) (ga sa) (off D sb sa) s ≤ b :=
  small_int _ (count_su _ _ fun v => by rw [Bool.and_eq_true, beq_iff, not_beq_iff]) (h.lefta s (by
    have := count_su (fun t => la D sa t s) (fun t => LA D sa t s) fun t => LA_iff t s
    unfold lf at g; omega))
theorem Close.inv_b (h : Close L a b D sb sa) (v : Fin n) : (L : Int) * (su fun s => bi (IV D sb sa v s)) ≤ a := small_int _ (count_su _ _ fun s => IV_iff v s) (h.invb v)
theorem Close.inv_a (h : Close L a b D sb sa) (s : Fin m) : (L : Int) * (su fun v => bi (IV D sb sa v s)) ≤ b := small_int _ (count_su _ _ fun v => IV_iff v s) (h.inva s)
theorem Close.total' (h : Close L a b D sb sa) : (L : Int) * (su fun v => su fun s => bi (!Nat.beq (off D sb sa v s) 0)) ≤ a * b := by
  have := small_int (X := su fun v => su fun s => bi (!Nat.beq (off D sb sa v s) 0)) _ (by
    unfold sumFin
    rw [sum_eq_lsum]
    exact lsum_ext (fun v => count_su _ _ fun s => not_beq_iff) _) h.total
  rwa [Int.natCast_mul] at this
theorem Close.total_a (h : Close L a b D sb sa) : (L : Int) * (su fun s => su fun v => bi (!Nat.beq (off D sb sa v s) 0)) ≤ b * a := by
  rw [su_comm fun s v => bi (!Nat.beq (off D sb sa v s) 0), Int.mul_comm (b : Int)]; exact h.total'
/-- few wrong edges at every vertex of the second part -/
theorem Close.weight_b (h : Close L a b D sb sa) (O : Fin n → Fin m → Bool) (hO : ∀ q p, O q p = true → OP D sb sa q p = true) {Rb : Fin n → Fin n → Bool} (hR : Ord (gb sb) Rb) :
    (L : Int) * (ct O * ct O) ≤ 6 * su fun q => su fun p => bi (O q p) * (a * (lf Rb q + 1)) := by
  refine Int.le_trans (hR.weight (gb_lt sb) (fun q => su fun p => bi (O q p)) (fun q => su_nonneg fun _ => bi_nonneg _) (by omega) fun q => Int.le_trans (Int.mul_le_mul_of_nonneg_left (su_le fun p => bi_le fun r => hO q p r) (by omega)) (h.opp_b q)) ?_
  exact Int.mul_le_mul_of_nonneg_left (su_le fun q => by rw [← su_smul']; exact Int.le_refl _) (by omega)
/-- few wrong edges at every vertex of the first part -/
theorem Close.weight_a (h : Close L a b D sb sa) (O : Fin n → Fin m → Bool) (hO : ∀ q p, O q p = true → OP D sb sa q p = true) {Ra : Fin m → Fin m → Bool} (hR : Ord (ga sa) Ra) :
    (L : Int) * (ct O * ct O) ≤ 6 * su fun q => su fun p => bi (O q p) * (b * (lf Ra p + 1)) := by
  have e : ct O = su fun p => su fun q => bi (O q p) := su_comm _
  rw [e, su_comm fun q p => bi (O q p) * (b * (lf Ra p + 1))]
  refine Int.le_trans (hR.weight h.ga_lt (fun p => su fun q => bi (O q p)) (fun p => su_nonneg fun _ => bi_nonneg _) (by omega) fun p => Int.le_trans (Int.mul_le_mul_of_nonneg_left (su_le fun q => bi_le fun r => hO q p r) (by omega)) (h.opp_a p)) ?_
  exact Int.mul_le_mul_of_nonneg_left (su_le fun p => by rw [← su_smul']; exact Int.le_refl _) (by omega)

/-! ## Wrong edges to a neighbouring group at the vertices on one side of a vertex -/
theorem Close.xr_before (h : Close L a b D sb sa) (hL : 1000 ≤ L) (hb : 100 ≤ b) (q : Fin n) :
    0 ≤ (su fun w => bi (LB D sb w q) * xr (gb sb) (ga sa) (off D sb sa) w) ∧ (L : Int) * (su fun w => bi (LB D sb w q) * xr (gb sb) (ga sa) (off D sb sa) w) ≤ 2 * a * lf (LB D sb) q := by
  have p0 : ∀ w, 0 ≤ xr (gb sb) (ga sa) (off D sb sa) w := fun w => su_nonneg fun _ => bi_nonneg _
  refine ⟨su_nonneg fun w => Int.mul_nonneg (bi_nonneg _) (p0 w), ?_⟩
  refine (ord_b h.rb).before _ p0 (by omega) (by omega) (by omega : (4 : Int) ≤ b) (fun w g => h.right_b w g) (Int.le_trans (Int.mul_le_mul_of_nonneg_left (su_le fun w => su_le fun t => bi_le fun r => ?_) (by omega)) h.total') q (h.sb_L q)
  exact (Bool.and_eq_true_iff.1 r).2
theorem Close.xl_before (h : Close L a b D sb sa) (hL : 1000 ≤ L) (hb : 100 ≤ b) (q : Fin n) :
    0 ≤ (su fun w => bi (LB D sb q w) * xl (gb sb) (ga sa) (off D sb sa) w) ∧ (L : Int) * (su fun w => bi (LB D sb q w) * xl (gb sb) (ga sa) (off D sb sa) w) ≤ 2 * a * rg (LB D sb) q := by
  have p0 : ∀ w, 0 ≤ xl (gb sb) (ga sa) (off D sb sa) w := fun w => su_nonneg fun _ => bi_nonneg _
  refine ⟨su_nonneg fun w => Int.mul_nonneg (bi_nonneg _) (p0 w), ?_⟩
  refine (ord_b h.rb).rev.before _ p0 (by omega) (by omega) (by omega : (4 : Int) ≤ b) (fun w g => h.left_b w g) (Int.le_trans (Int.mul_le_mul_of_nonneg_left (su_le fun w => su_le fun t => bi_le fun r => ?_) (by omega)) h.total') q (h.sb_L q)
  exact (Bool.and_eq_true_iff.1 r).2
theorem Close.yr_before (h : Close L a b D sb sa) (hL : 1000 ≤ L) (ha : 100 ≤ a) (p : Fin m) :
    0 ≤ (su fun t => bi (LA D sa t p) * yr (gb sb) (ga sa) (off D sb sa) t) ∧ (L : Int) * (su fun t => bi (LA D sa t p) * yr (gb sb) (ga sa) (off D sb sa) t) ≤ 2 * b * lf (LA D sa) p := by
  have p0 : ∀ w, 0 ≤ yr (gb sb) (ga sa) (off D sb sa) w := fun w => su_nonneg fun _ => bi_nonneg _
  refine ⟨su_nonneg fun w => Int.mul_nonneg (bi_nonneg _) (p0 w), ?_⟩
  refine (ord_a h.ra).before _ p0 (by omega) (by omega) (by omega : (4 : Int) ≤ a) (fun w g => h.right_a w g) (Int.le_trans (Int.mul_le_mul_of_nonneg_left (su_le fun w => su_le fun t => bi_le fun r => ?_) (by omega)) h.total_a) p (h.sa_L p)
  exact (Bool.and_eq_true_iff.1 r).2
theorem Close.yl_before (h : Close L a b D sb sa) (hL : 1000 ≤ L) (ha : 100 ≤ a) (p : Fin m) :
    0 ≤ (su fun t => bi (LA D sa p t) * yl (gb sb) (ga sa) (off D sb sa) t) ∧ (L : Int) * (su fun t => bi (LA D sa p t) * yl (gb sb) (ga sa) (off D sb sa) t) ≤ 2 * b * rg (LA D sa) p := by
  have p0 : ∀ w, 0 ≤ yl (gb sb) (ga sa) (off D sb sa) w := fun w => su_nonneg fun _ => bi_nonneg _
  refine ⟨su_nonneg fun w => Int.mul_nonneg (bi_nonneg _) (p0 w), ?_⟩
  refine (ord_a h.ra).rev.before _ p0 (by omega) (by omega) (by omega : (4 : Int) ≤ a) (fun w g => h.left_a w g) (Int.le_trans (Int.mul_le_mul_of_nonneg_left (su_le fun w => su_le fun t => bi_le fun r => ?_) (by omega)) h.total_a) p (h.sa_L p)
  exact (Bool.and_eq_true_iff.1 r).2

/-! ## Groups that are too large -/
theorem Close.large_a (h : Close L a b D sb sa) (hL : 1000 ≤ L) (hb : 100 ≤ b) :
    2 * ((b : Int) * excess (ga sa) a * (b * excess (ga sa) a)) ≤ 9 * su fun v => su fun w => bi (LB D sb v w) * (2 * (pos (dev (ga sa) a (pl (gb sb v) 1)) * (pos (dev (ga sa) a (pl (gb sb v) 1)) + 1))) :=
  gain_large (ord_b h.rb) (gb_lt sb) hb (fun _ hj => (h.sb_int hL hj).1) (fun i => pos (dev (ga sa) a i)) (fun _ => pos_nonneg _) _ (fun j => pl j 1) (Or.inl ⟨rfl, rfl, rfl⟩) rfl
theorem Close.large_b (h : Close L a b D sb sa) (hL : 1000 ≤ L) (ha : 100 ≤ a) :
    2 * ((a : Int) * excess (gb sb) b * (a * excess (gb sb) b)) ≤ 9 * su fun s => su fun t => bi (LA D sa s t) * (2 * (pos (dev (gb sb) b (pl (ga sa s) 2)) * (pos (dev (gb sb) b (pl (ga sa s) 2)) + 1))) :=
  gain_large (ord_a h.ra) h.ga_lt ha (fun _ hj => (h.sa_int hL hj).1) (fun i => pos (dev (gb sb) b i)) (fun _ => pos_nonneg _) _ (fun j => pl j 2) (Or.inr ⟨rfl, rfl, rfl⟩) rfl
end
end BookCrossing.Stable
