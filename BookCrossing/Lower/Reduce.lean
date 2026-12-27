import BookCrossing.Exact.Both
import BookCrossing.Lower.Order
import BookCrossing.Lower.Struct
import BookCrossing.Ratio.Final
/-!
# The reduction to the main case

If there is a wrong edge between opposite groups that does not belong to one of the two corners, or if the groups of the second part do not have the right sizes, then the number of crossings is larger than
in the best drawings of `Ratio/Exists.lean`.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag BookCrossing.Ratio

/-! ## All numbers are large enough -/
/-- the parameters `s` and `s'` for the influence of the wrong edges to neighbouring groups; all numbers that depend on `C` are small compared with `a` -/
structure Nums (C : Int) (L a b : Nat) (s s' : Int) : Prop where
  L1 : 1000 ≤ L
  s1 : 1 ≤ s
  s1' : 1 ≤ s'
  sa : 4 * (a : Int) ≤ s * L
  sb : 4 * (b : Int) ≤ s' * L
  z1 : 2000 * (s * ((C + 1) * (C + 1))) ≤ a
  z2 : 2000 * (s' * ((C + 1) * (C + 1))) ≤ a
  z3 : 1000 * KC C ≤ a
  z4 : 100000 * ((C + 1) * (C + 1)) ≤ a
  z5 : 1000 * (((a : Int) + b + 1) * C + KC C) ≤ (a : Int) * a
theorem Big.nums {C : Int} {L a b : Nat} (z : Big C L a b) : ∃ s s' : Int, Nums C L a b s s' := by
  have hC := z.hC
  obtain ⟨P, hP⟩ : ∃ P : Int, P = (C + 1) * (C + 1) := ⟨_, rfl⟩
  have hL := z.hL
  have ha := z.ha
  have hba := z.hba
  unfold G0 at hL ha
  rw [← hP] at hL ha
  have P4 : 4 ≤ P := by rw [hP]; have := Int.mul_le_mul (by omega : 2 ≤ C + 1) (by omega : 2 ≤ C + 1) (by omega) (by omega); omega
  have CP : 2 * C ≤ P := by rw [hP]; have := mul_self_nonneg C; grind
  have p2 : 4 * P ≤ P * P := Int.mul_le_mul_of_nonneg_right P4 (by omega)
  have p3 : 16 * (P * P) ≤ P * P * (P * P) := Int.mul_le_mul_of_nonneg_right (by omega : 16 ≤ P * P) (by omega)
  have p4 : 4 * P * (P * P) ≤ P * P * (P * P) := Int.mul_le_mul_of_nonneg_right p2 (by omega)
  have a0 : 0 ≤ (a : Int) := by omega
  -- the numbers `s` and `s'`
  have key : ∀ x : Int, 0 ≤ x → ∃ t : Int, 0 ≤ t ∧ x ≤ (t + 1) * L ∧ 1000000000000000 * (t * (P * P * (P * P))) ≤ x := fun x hx => by
    have L0 : 0 < (L : Int) := by omega
    refine ⟨x / L, Int.ediv_nonneg hx (by omega), ?_, ?_⟩
    · have := Int.mul_ediv_add_emod x L
      have := Int.emod_lt_of_pos x L0
      rw [Int.add_mul, Int.one_mul, Int.mul_comm (x / L)]; omega
    · have h1 := Int.mul_le_mul_of_nonneg_left hL (Int.ediv_nonneg hx (by omega) : 0 ≤ x / (L : Int))
      have h2 : x / L * (L : Int) ≤ x := Int.ediv_mul_le x (by omega)
      have h3 : x / L * (1000000000000000 * (P * P * (P * P))) = 1000000000000000 * (x / L * (P * P * (P * P))) := Int.mul_left_comm _ _ _
      omega
  obtain ⟨t, t0, t1, t2⟩ := key (4 * a) (by omega)
  obtain ⟨t', t0', t1', t2'⟩ := key (4 * b) (by omega)
  have q1 : t * P ≤ t * (P * P * (P * P)) := Int.mul_le_mul_of_nonneg_left (by omega) t0
  have q2 : t' * P * P ≤ t' * (P * P * (P * P)) := by
    have := Int.mul_le_mul_of_nonneg_left (by omega : P * P ≤ P * P * (P * P)) t0'; rwa [← Int.mul_assoc] at this
  have q3 : C * a ≤ P * a := Int.mul_le_mul_of_nonneg_right (by omega) a0
  have q4 : 100000000000000 * (t' * P) ≤ a := by
    refine Int.le_of_mul_le_mul_right (a := P) ?_ (by omega)
    have e1 : 100000000000000 * (t' * P) * P = 100000000000000 * (t' * P * P) := Int.mul_assoc _ _ _
    rw [e1, Int.mul_comm (a : Int) P]; omega
  have K1 : KC C ≤ 100 * (P * P) := by
    have e : KC C = 48 * (C * (C * C)) + 28 * (C * C) + 8 := by unfold KC; grind
    have c2 : C * C ≤ P := by rw [hP]; grind
    have c3 : C * (C * C) ≤ P * P := Int.mul_le_mul (by omega) c2 (mul_self_nonneg C) (by omega)
    omega
  have e1 : (t + 1) * P = t * P + P := by grind
  have e2 : (t' + 1) * P = t' * P + P := by grind
  have g1 : ((a : Int) + b + 1) * C ≤ (P + 2) * a * P := Int.mul_le_mul (by
    have : (P + 2) * (a : Int) = P * a + 2 * a := by grind
    omega) (by omega) (by omega) (Int.mul_nonneg (by omega) a0)
  have g2 : (P + 2) * a * P ≤ 2 * (P * P) * a := by
    have := Int.mul_nonneg (Int.mul_nonneg (by omega : 0 ≤ P) (by omega : 0 ≤ P - 2)) a0; grind
  have g3 : 1000000 * (P * P) * a ≤ a * a := Int.mul_le_mul_of_nonneg_right (by omega) a0
  have g4 : P * P ≤ P * P * a := by
    have := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ (a : Int)) (by omega : 0 ≤ P * P); omega
  have e3 : 1000000 * (P * P) * a = 1000000 * (P * P * a) := Int.mul_assoc _ _ _
  have e4 : 2 * (P * P) * a = 2 * (P * P * a) := Int.mul_assoc _ _ _
  refine ⟨t + 1, t' + 1, by omega, by omega, by omega, by omega, by omega, ?_, ?_, by omega, by rw [← hP]; omega, by omega⟩ <;> rw [← hP]
  · rw [e1]; omega
  · rw [e2]; omega
theorem Nums.small {C : Int} {L a b : Nat} {s s' : Int} (z : Nums C L a b s s') (hC : 1 ≤ C) : 2000 * s ≤ a ∧ 2000 * s' ≤ a ∧ 100000 ≤ a := by
  have := z.s1
  have := z.s1'
  have := z.z1
  have := z.z2
  have := z.z4
  have p : 1 ≤ (C + 1) * (C + 1) := by have := Int.mul_le_mul (by omega : 1 ≤ C + 1) (by omega : 1 ≤ C + 1) (by omega) (by omega); omega
  have p1 := Int.mul_le_mul_of_nonneg_left p (by omega : 0 ≤ s)
  have p2 := Int.mul_le_mul_of_nonneg_left p (by omega : 0 ≤ s')
  omega

/-! ## The value of an edge -/
/-- an edge at the first vertex of a group of the first part -/
theorem few_first {a b l r r' h0 h1 h2 e1 e2 X Y s : Int} (s1 : l + r + 1 = b + h0) (s2 : 0 + r' + 1 = a + e1) (hX : 2 * X ≤ s * l) (hY : 2 * Y ≤ 0) :
    corner a b h0 h1 e1 e2 + (2 * a - 1 - s) * l ≤ few a b l r 0 r' h0 h1 h2 0 e1 e2 X Y := by
  rw [few_eq s1 s2]
  have e : (2 * a - 1 - s) * l = l * (2 * a + 0 - 1) - s * l := by grind
  rw [e, Int.zero_mul, Int.mul_zero]; omega
theorem zero_small {L X : Int} (hL : 0 < L) (h : L * X ≤ 0) : 2 * X ≤ 0 := by
  have := Int.le_of_mul_le_mul_left (a := L) (b := X) (c := 0) (by omega) hL
  omega
/-- an edge at another vertex -/
theorem few_next {a b l r l' r' h0 h1 h2 e0 e1 e2 X Y s s' : Int} (hl : 0 ≤ l) (hl' : 1 ≤ l') (hr : 0 ≤ r) (hr' : 0 ≤ r') (s1 : l + r + 1 = b + h0) (s2 : l' + r' + 1 = a + e1)
    (e0' : -2 ≤ e0) (e1' : e1 ≤ 0) (h0' : h0 ≤ 0) (h2' : -2 ≤ h2) (hX : 2 * X ≤ s * l) (hY : 2 * Y ≤ s' * l') (sa : s + 3 ≤ a) (sb : s' + 3 ≤ b) :
    corner a b h0 h1 e1 e2 + (2 * b - 3 - s') ≤ few a b l r l' r' h0 h1 h2 e0 e1 e2 X Y := by
  rw [few_eq s1 s2]
  have t1 : l * (2 * a - 3) ≤ l * (2 * a + e0 - 1) := Int.mul_le_mul_of_nonneg_left (by omega) hl
  have t2 : l' * (2 * b - 3) ≤ l' * (2 * b + h2 - 1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have p1 := Int.mul_nonneg hl (by omega : 0 ≤ 2 * a - 5 - s - (l' - 1))
  have p2 := Int.mul_nonneg (by omega : 0 ≤ l' - 1) (by omega : 0 ≤ 2 * b - 3 - s' - l)
  grind

section
variable {m n L a b : Nat} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat}
/-- **The value of a wrong edge with `f = 2`** at the first vertex of a group of the first part, or at another vertex -/
theorem Close.GL_first (h : Close L a b D sb sa) (hL : 1000 ≤ L) (ha : 100 ≤ a) (hb : 100 ≤ b) {s : Int} (sa' : 4 * (a : Int) ≤ s * L)
    {q : Fin n} {p : Fin m} (r : OL (gb sb) (ga sa) (off D sb sa) q p = true) (e0 : dev (ga sa) a (gb sb q) = 0) (lp : lf (LA D sa) p = 0) :
    corner a b (dev (gb sb) b (gb sb q)) (dev (gb sb) b (pl (gb sb q) 1)) (dev (ga sa) a (pl (gb sb q) 1)) (dev (ga sa) a (pl (gb sb q) 2)) + (2 * a - 1 - s) * lf (LB D sb) q ≤ GL a b D sb sa q p := by
  have s1 := (ord_b (D := D) h.rb).size q
  have s2 := (ord_a (D := D) h.ra).size p
  have ip : ga sa p = pl (gb sb q) 1 := ol_iff r
  have hY := zero_small (L := (L : Int)) (by omega) (by have := (h.yr_before hL ha p).2; rwa [lp, Int.mul_zero] at this)
  rw [GL_eq ip]
  rw [lp] at s2 ⊢
  rw [e0]
  exact few_first (by unfold dev; omega) (by rw [← ip]; unfold dev; omega) (before_small (by omega) (lf_nonneg q) (h.xr_before hL hb q).2 sa') hY
theorem Close.GL_next (h : Close L a b D sb sa) (hL : 1000 ≤ L) (hm2 : 3 * a ≤ m + 2) (hn2 : 3 * b ≤ n + 2) (ha : 100 ≤ a) (hb : 100 ≤ b) (hX : excess (ga sa) a = 0) (hY : excess (gb sb) b = 0)
    {s s' : Int} (sa' : 4 * (a : Int) ≤ s * L) (sb' : 4 * (b : Int) ≤ s' * L) (sa3 : s + 3 ≤ a) (sb3 : s' + 3 ≤ b)
    {q : Fin n} {p : Fin m} (r : OL (gb sb) (ga sa) (off D sb sa) q p = true) (lp : 1 ≤ lf (LA D sa) p) :
    corner a b (dev (gb sb) b (gb sb q)) (dev (gb sb) b (pl (gb sb q) 1)) (dev (ga sa) a (pl (gb sb q) 1)) (dev (ga sa) a (pl (gb sb q) 2)) + (2 * b - 3 - s') ≤ GL a b D sb sa q p := by
  have jq := gb_lt sb q
  have s1 := (ord_b (D := D) h.rb).size q
  have s2 := (ord_a (D := D) h.ra).size p
  have ip : ga sa p = pl (gb sb q) 1 := ol_iff r
  rw [GL_eq ip]
  exact few_next (lf_nonneg q) lp (rg_nonneg q) (rg_nonneg p) (by unfold dev; omega) (by rw [← ip]; unfold dev; omega) (dev_two h.ga_lt hX hm2 jq) (dev_neg hX (pl_lt _ _)) (dev_neg hY jq) (dev_two (gb_lt sb) hY hn2 (pl_lt _ _))
    (before_small (by omega) (lf_nonneg q) (h.xr_before hL hb q).2 sa') (before_small (by omega) (lf_nonneg p) (h.yr_before hL ha p).2 sb') sa3 sb3
/-- **The value of a wrong edge with `f = 1`** at the last vertex of a group of the first part, or at another vertex -/
theorem Close.GR_first (h : Close L a b D sb sa) (hL : 1000 ≤ L) (ha : 100 ≤ a) (hb : 100 ≤ b) {s : Int} (sa' : 4 * (a : Int) ≤ s * L)
    {q : Fin n} {p : Fin m} (r : OR (gb sb) (ga sa) (off D sb sa) q p = true) (e0 : dev (ga sa) a (pl (gb sb q) 2) = 0) (lp : rg (LA D sa) p = 0) :
    corner a b (dev (gb sb) b (gb sb q)) (dev (gb sb) b (pl (gb sb q) 2)) (dev (ga sa) a (pl (gb sb q) 1)) (dev (ga sa) a (gb sb q)) + (2 * a - 1 - s) * rg (LB D sb) q ≤ GR a b D sb sa q p := by
  have s1 := (ord_b (D := D) h.rb).size q
  have s2 := (ord_a (D := D) h.ra).size p
  have ip : ga sa p = pl (gb sb q) 1 := or_iff r
  have hY := zero_small (L := (L : Int)) (by omega) (by have := (h.yl_before hL ha p).2; rwa [lp, Int.mul_zero] at this)
  rw [GR_eq ip]
  rw [lp] at s2 ⊢
  rw [e0]
  exact few_first (by unfold dev; omega) (by rw [← ip]; unfold dev; omega) (before_small (by omega) (rg_nonneg q) (h.xl_before hL hb q).2 sa') hY
theorem Close.GR_next (h : Close L a b D sb sa) (hL : 1000 ≤ L) (hm2 : 3 * a ≤ m + 2) (hn2 : 3 * b ≤ n + 2) (ha : 100 ≤ a) (hb : 100 ≤ b) (hX : excess (ga sa) a = 0) (hY : excess (gb sb) b = 0)
    {s s' : Int} (sa' : 4 * (a : Int) ≤ s * L) (sb' : 4 * (b : Int) ≤ s' * L) (sa3 : s + 3 ≤ a) (sb3 : s' + 3 ≤ b)
    {q : Fin n} {p : Fin m} (r : OR (gb sb) (ga sa) (off D sb sa) q p = true) (lp : 1 ≤ rg (LA D sa) p) :
    corner a b (dev (gb sb) b (gb sb q)) (dev (gb sb) b (pl (gb sb q) 2)) (dev (ga sa) a (pl (gb sb q) 1)) (dev (ga sa) a (gb sb q)) + (2 * b - 3 - s') ≤ GR a b D sb sa q p := by
  have jq := gb_lt sb q
  have s1 := (ord_b (D := D) h.rb).size q
  have s2 := (ord_a (D := D) h.ra).size p
  have ip : ga sa p = pl (gb sb q) 1 := or_iff r
  rw [GR_eq ip]
  exact few_next (rg_nonneg q) lp (lf_nonneg q) (lf_nonneg p) (by unfold dev; omega) (by rw [← ip]; unfold dev; omega) (dev_two h.ga_lt hX hm2 (pl_lt _ _)) (dev_neg hX (pl_lt _ _)) (dev_neg hY jq) (dev_two (gb_lt sb) hY hn2 (pl_lt _ _))
    (before_small (by omega) (rg_nonneg q) (h.xl_before hL hb q).2 sa') (before_small (by omega) (rg_nonneg p) (h.yl_before hL ha p).2 sb') sa3 sb3
end

/-! ## The wrong edges at the first vertex of a group -/
section
variable {n m : Nat} {J : Fin n → Nat} {I : Fin m → Nat} {Rb : Fin n → Fin n → Bool} {Ra : Fin m → Fin m → Bool}
/-- edges between the first vertex of a group and vertices of another group: these vertices have different ranks -/
theorem rank_first (ob : Ord J Rb) (oa : Ord I Ra) (O : Fin n → Fin m → Bool) (c c' : Nat) (h : ∀ q p, O q p = true → J q = c ∧ I p = c' ∧ lf Ra p = 0) :
    ct O * ct O ≤ su fun q => su fun p => bi (O q p) * (2 * lf Rb q + 1) := by
  by_cases g : 1 ≤ ct O
  · obtain ⟨q0, p0, r0⟩ := ct_exists g
    have h0 := h q0 p0 r0
    have e : ∀ q p, bi (O q p) = bi (decide (p0 = p)) * bi (O q p) := fun q p => by
      cases r : O q p
      · rw [bi_false (p := false) rfl, Int.mul_zero]
      · have h1 := h q p r
        have : p = p0 := oa.first_unique h0.2.2 (h1.2.1.trans h0.2.1.symm) h1.2.2
        rw [bi_true (decide_eq_true this.symm)]; rfl
    have e1 : ct O = su fun q => bi (O q p0) := su_congr fun q => (su_congr (e q)).trans (su_eq p0 fun p => bi (O q p))
    have e2 : (su fun q => su fun p => bi (O q p) * (2 * lf Rb q + 1)) = su fun q => bi (O q p0) * (2 * lf Rb q + 1) := su_congr fun q => by
      rw [su_smul']
      exact congrArg (· * _) ((su_congr (e q)).trans (su_eq p0 fun p => bi (O q p)))
    rw [e1, e2]
    exact ob.rank (fun q => O q p0) c fun q r => (h q p0 r).1
  · have g0 := ct_nonneg O
    rw [(by omega : ct O = 0), Int.mul_zero]
    exact su_nonneg fun q => su_nonneg fun p => Int.mul_nonneg (bi_nonneg _) (by have := lf_nonneg (R := Rb) q; omega)

/-- **The sum of the values of the wrong edges of one type.** There are `k` edges between the group `c` and the first vertex of the group `c'`, and `e` other edges. -/
theorem corner_sum (ob : Ord J Rb) (oa : Ord I Ra) (O : Fin n → Fin m → Bool) (Val : Fin n → Fin m → Int) (c c' : Nat) {V t δ : Int} (ht : 0 ≤ t)
    (h : ∀ q p, O q p = true → (J q = c ∧ I p = c' ∧ lf Ra p = 0 ∧ V + t * lf Rb q ≤ Val q p) ∨ δ ≤ Val q p) :
    ∃ k e : Nat, (k : Int) + e = ct O ∧ (e = 0 → ∀ q p, O q p = true → J q = c ∧ lf Ra p = 0) ∧
      2 * (V * k) + t * (k * k - k) + 2 * (δ * e) ≤ 2 * su fun q => su fun p => bi (O q p) * Val q p := by
  obtain ⟨S, hS⟩ : ∃ S : Fin n → Fin m → Bool, S = fun q p => decide (J q = c ∧ I p = c' ∧ lf Ra p = 0 ∧ V + t * lf Rb q ≤ Val q p) := ⟨_, rfl⟩
  obtain ⟨O0, h0⟩ : ∃ O0 : Fin n → Fin m → Bool, O0 = fun q p => O q p && S q p := ⟨_, rfl⟩
  obtain ⟨O1, h1⟩ : ∃ O1 : Fin n → Fin m → Bool, O1 = fun q p => O q p && !S q p := ⟨_, rfl⟩
  have r0 : ∀ q p, O0 q p = true → O q p = true ∧ J q = c ∧ I p = c' ∧ lf Ra p = 0 ∧ V + t * lf Rb q ≤ Val q p := fun q p r => by
    rw [h0, hS] at r
    have r := Bool.and_eq_true_iff.1 r
    exact ⟨r.1, of_decide_eq_true r.2⟩
  have r1 : ∀ q p, O1 q p = true → O q p = true ∧ δ ≤ Val q p := fun q p r => by
    rw [h1, hS] at r
    have r := Bool.and_eq_true_iff.1 r
    refine ⟨r.1, (h q p r.1).resolve_left fun g => ?_⟩
    have : (!decide _) = true := r.2
    rw [decide_eq_true g] at this; exact Bool.noConfusion this
  have sp : ∀ q p, bi (O q p) = bi (O0 q p) + bi (O1 q p) := fun q p => by rw [h0, h1]; dsimp only; cases O q p <;> cases S q p <;> rfl
  have sc : ct O = ct O0 + ct O1 := by
    unfold ct
    rw [← su_add]; refine su_congr fun q => ?_
    rw [← su_add]; exact su_congr fun p => sp q p
  have n0 := ct_nonneg O0
  have n1 := ct_nonneg O1
  refine ⟨(ct O0).toNat, (ct O1).toNat, by omega, fun z q p r => ?_, ?_⟩
  · have k := sp q p
    rw [bi_true r, bi_false (ct_zero (by omega : ct O1 = 0) q p)] at k
    cases e : O0 q p
    · rw [bi_false e] at k; omega
    · have := r0 q p e; exact ⟨this.2.1, this.2.2.2.1⟩
  · rw [Int.toNat_of_nonneg n0, Int.toNat_of_nonneg n1]
    have k := rank_first ob oa O0 c c' fun q p r => ⟨(r0 q p r).2.1, (r0 q p r).2.2.1, (r0 q p r).2.2.2.1⟩
    have k := Int.mul_le_mul_of_nonneg_left k ht
    have z : t * (su fun q => su fun p => bi (O0 q p) * (2 * lf Rb q + 1)) + (2 * V - t) * ct O0 + 2 * δ * ct O1 ≤ 2 * su fun q => su fun p => bi (O q p) * Val q p := by
      unfold ct
      rw [← su_smul t, ← su_smul (2 * V - t), ← su_smul (2 * δ), ← su_smul 2, ← su_add, ← su_add]
      refine su_le fun q => ?_
      rw [← su_smul t, ← su_smul (2 * V - t), ← su_smul (2 * δ), ← su_smul 2, ← su_add, ← su_add]
      refine su_le fun p => ?_
      rw [sp q p]
      cases e0 : O0 q p <;> cases e1 : O1 q p <;> simp only [bi_false (p := false) rfl, bi_true (p := true) rfl]
      · omega
      · have := (r1 q p e1).2; omega
      · have := (r0 q p e0).2.2.2.2; grind
      · rw [h0] at e0; rw [h1] at e1
        have e0 := (Bool.and_eq_true_iff.1 e0).2
        have e1 := (Bool.and_eq_true_iff.1 e1).2
        rw [e0] at e1; exact Bool.noConfusion e1
    grind
end

/-! ## The number of crossings that `k` and `l` wrong edges save -/
/-- `w m n k l` without its last summand, for `m = 3 a - 2` -/
theorem w_low {m n a b : Nat} (hm : m + 2 = 3 * a) (k l : Nat) :
    (n = 3 * b → (b : Int) * (k + l) - (a - 1) * (k * k + l * l) - k * l ≤ w m n k l) ∧
    (n + 1 = 3 * b → ((b : Int) - 1) * (k + l) - (a - 1) * (k * k - k + l * l - l) - k * l ≤ w m n k l) ∧
    (n + 2 = 3 * b → ((b : Int) - 1) * (k + l) - (a - 1) * (k * k - k + l * l) - k * l ≤ w m n k l) := by
  have e : ((m / 3 : Nat) : Int) = a - 1 := by omega
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have e' : ((n / 3 : Nat) : Int) = b := by omega
    unfold w; dsimp only
    rw [ite_eq_left (by omega), e, e']; omega
  · have e' : ((n / 3 : Nat) : Int) = b - 1 := by omega
    unfold w; dsimp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega), e, e']; omega
  · have e' : ((n / 3 : Nat) : Int) = b - 1 := by omega
    unfold w; dsimp only
    rw [ite_eq_right (by omega), ite_eq_left (by omega), e, e']; omega
/-- one wrong edge saves at least `b - a + 1` crossings -/
theorem w_one {m n a b : Nat} (hm : m + 2 = 3 * a) (hn : n ≤ 3 * b) (hn2 : 3 * b ≤ n + 2) : (b : Int) - a ≤ w m n 1 0 := by
  have k := w_low (n := n) (b := b) hm 1 0
  rcases (by omega : n = 3 * b ∨ n + 1 = 3 * b ∨ n + 2 = 3 * b) with r | r | r
  · have := k.1 r; simp only [Int.ofNat_one, Int.ofNat_zero] at this; omega
  · have := k.2.1 r; simp only [Int.ofNat_one, Int.ofNat_zero] at this; omega
  · have := k.2.2 r; simp only [Int.ofNat_one, Int.ofNat_zero] at this; omega
theorem w_one_one {m n a b : Nat} (hm : m + 2 = 3 * a) (hn : n + 2 = 3 * b) : 2 * (b : Int) - a - 2 ≤ w m n 1 1 := by
  have k := (w_low (n := n) (b := b) hm 1 1).2.2 hn
  simp only [Int.ofNat_one] at k; omega

/-! ## The four cases -/
/-- the value of a corner if no vertex is missing in the second group of the first part -/
theorem corner_b {a b h0 h1 e1 e2 : Int} (ha : 0 ≤ a) (h1' : -1 ≤ h1) (h0' : h0 ≤ 0) (e1' : e1 ≤ 0) (e2' : e2 = 0) : b - 1 ≤ corner a b h0 h1 e1 e2 := by
  rw [corner_eq, e2']
  have p := Int.mul_nonneg ha (by omega : 0 ≤ h1 + 1)
  have q := mul_np e1' h0'
  omega
section
variable {m n L a b : Nat} {C s s' : Int} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat}
/-- **No two vertices are missing in one group.** -/
theorem Few.reduce_none (h : Few C L a b D sb sa) (z : Nums C L a b s s') (hC : 1 ≤ C) (hab : a ≤ b) (hm2 : 3 * a ≤ m + 2) (hn2 : 3 * b ≤ n + 2)
    (ei : ∀ i, i < 3 → -1 ≤ dev (ga sa) a i) (ej : ∀ j, j < 3 → -1 ≤ dev (gb sb) b j) : tri a (3 * a - m) * tri b (3 * b - n) ≤ 4 * crossings D + KC C := by
  have sm := z.small hC
  have hL := z.L1
  have q1 := z.s1
  have q2 := z.s1'
  have sl := slack_nonneg (D := D) h.hX h.hY
  have t := h.near.total_few hm2 hn2 h.hX h.hY h.hM h.hI
  have e0 := fun j (hj : j < 3) => dev_neg h.hX hj
  have h0 := fun j (hj : j < 3) => dev_neg h.hY hj
  have v1 := edges_ge (OL (gb sb) (ga sa) (off D sb sa)) (GL a b D sb sa) (v := 0) fun q p r => by
    have k := corner_one (a := a) (b := b) (by omega) (by omega) (h0 _ (pl_lt (gb sb q) 1)) (ej _ (pl_lt (gb sb q) 1)) (h0 _ (gb_lt sb q)) (e0 _ (pl_lt (gb sb q) 1)) (ei _ (pl_lt (gb sb q) 2)) (e0 _ (pl_lt (gb sb q) 2))
    rcases h.near.GL_ge hL hm2 hn2 (by omega) (by omega) h.hX h.hY (by omega) (by omega) z.sa z.sb (G := 0) (by omega) (by omega) (by omega) (by omega) (by omega) q p r with x | x <;> omega
  have v2 := edges_ge (OR (gb sb) (ga sa) (off D sb sa)) (GR a b D sb sa) (v := 0) fun q p r => by
    have k := corner_one (a := a) (b := b) (by omega) (by omega) (h0 _ (pl_lt (gb sb q) 2)) (ej _ (pl_lt (gb sb q) 2)) (h0 _ (gb_lt sb q)) (e0 _ (pl_lt (gb sb q) 1)) (ei _ (gb_lt sb q)) (e0 _ (gb_lt sb q))
    rcases h.near.GR_ge hL hm2 hn2 (by omega) (by omega) h.hX h.hY (by omega) (by omega) z.sa z.sb (G := 0) (by omega) (by omega) (by omega) (by omega) (by omega) q p r with x | x <;> omega
  rw [Int.zero_mul] at v1 v2
  omega

/-- **Two vertices are missing in one group of the second part**, and in no group of the first part. -/
theorem Few.reduce_b (h : Few C L a b D sb sa) (z : Nums C L a b s s') (hC : 1 ≤ C) (hab : a ≤ b) (hm2 : 3 * a ≤ m + 2) (hn2 : 3 * b ≤ n + 2)
    (ei : ∀ i, i < 3 → -1 ≤ dev (ga sa) a i) {j : Nat} (hj : j < 3) (u0 : dev (gb sb) b j = -2) (u1 : dev (gb sb) b (pl j 1) = 0) (u2 : dev (gb sb) b (pl j 2) = 0) :
    tri a (3 * a - m) * tri b (3 * b - n) ≤ 4 * crossings D + 8 * a + KC C := by
  have sm := z.small hC
  have hL := z.L1
  have q1 := z.s1
  have q2 := z.s1'
  have pp := pl_12 hj
  have ob := ord_b (D := D) h.near.rb
  have oa := ord_a (D := D) h.near.ra
  have sl := slack_nonneg (D := D) h.hX h.hY
  have t := h.near.total_few hm2 hn2 h.hX h.hY h.hM h.hI
  have e0 := fun j (hj : j < 3) => dev_neg h.hX hj
  have h0 := fun j (hj : j < 3) => dev_neg h.hY hj
  have three : ∀ q : Fin n, gb sb q = j ∨ gb sb q = pl j 1 ∨ gb sb q = pl j 2 := fun q => by
    have := gb_lt sb q
    have : pl j 1 = (j + 1) % 3 := rfl
    have : pl j 2 = (j + 2) % 3 := rfl
    omega
  have two : ∀ e : Int, -1 ≤ e → e ≤ 0 → 1 - a ≤ b * (e + 1) - a - 2 * e - 1 := fun e h1 h2 => by
    rcases (by omega : e = 0 ∨ e = -1) with r | r <;> rw [r] <;> omega
  have eL := h.near.GL_ge hL hm2 hn2 (by omega) (by omega) h.hX h.hY (by omega) (by omega) z.sa z.sb (G := a - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
  have eR := h.near.GR_ge hL hm2 hn2 (by omega) (by omega) h.hX h.hY (by omega) (by omega) z.sa z.sb (G := a - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨L0, L1, bL, sL, vL⟩ := split_two (OL (gb sb) (ga sa) (off D sb sa)) (fun q p => decide (lf (LB D sb) q = 0 ∧ lf (LA D sa) p = 0 ∧ gb sb q = pl j 2)) (GL a b D sb sa) (1 - a) 0 fun q p r => by
    have k := eL q p r
    rcases three q with g | g | g
    · right
      have := corner_far (a := a) (b := b) (h0 := dev (gb sb) b (gb sb q)) (h1 := dev (gb sb) b (pl (gb sb q) 1)) (e1 := dev (ga sa) a (pl (gb sb q) 1)) (e2 := dev (ga sa) a (pl (gb sb q) 2)) (by omega) (by rw [g]; exact u1) (h0 _ (gb_lt sb q)) (e0 _ (pl_lt _ _)) (ei _ (pl_lt _ _))
      omega
    · right
      have := corner_far (a := a) (b := b) (h0 := dev (gb sb) b (gb sb q)) (h1 := dev (gb sb) b (pl (gb sb q) 1)) (e1 := dev (ga sa) a (pl (gb sb q) 1)) (e2 := dev (ga sa) a (pl (gb sb q) 2)) (by omega) (by rw [g, pp.1]; exact u2) (h0 _ (gb_lt sb q)) (e0 _ (pl_lt _ _)) (ei _ (pl_lt _ _))
      omega
    · have c := corner_two (a := a) (b := b) (h0 := dev (gb sb) b (gb sb q)) (h1 := dev (gb sb) b (pl (gb sb q) 1)) (e1 := dev (ga sa) a (pl (gb sb q) 1)) (e2 := dev (ga sa) a (pl (gb sb q) 2)) (by rw [g]; exact u2) (by rw [g, pp.2.2.1]; exact u0)
      have := two _ (ei _ (pl_lt (gb sb q) 2)) (e0 _ (pl_lt (gb sb q) 2))
      rcases k with k | k
      · exact Or.inl ⟨decide_eq_true ⟨k.1, k.2.1, g⟩, by omega⟩
      · right; omega
  obtain ⟨R0, R1, bR, sR, vR⟩ := split_two (OR (gb sb) (ga sa) (off D sb sa)) (fun q p => decide (rg (LB D sb) q = 0 ∧ rg (LA D sa) p = 0 ∧ gb sb q = pl j 1)) (GR a b D sb sa) (1 - a) 0 fun q p r => by
    have k := eR q p r
    rcases three q with g | g | g
    · right
      have := corner_far (a := a) (b := b) (h0 := dev (gb sb) b (gb sb q)) (h1 := dev (gb sb) b (pl (gb sb q) 2)) (e1 := dev (ga sa) a (pl (gb sb q) 1)) (e2 := dev (ga sa) a (gb sb q)) (by omega) (by rw [g]; exact u2) (h0 _ (gb_lt sb q)) (e0 _ (pl_lt _ _)) (ei _ (gb_lt sb q))
      omega
    · have c := corner_two (a := a) (b := b) (h0 := dev (gb sb) b (gb sb q)) (h1 := dev (gb sb) b (pl (gb sb q) 2)) (e1 := dev (ga sa) a (pl (gb sb q) 1)) (e2 := dev (ga sa) a (gb sb q)) (by rw [g]; exact u1) (by rw [g, pp.2.1]; exact u0)
      have := two _ (ei _ (gb_lt sb q)) (e0 _ (gb_lt sb q))
      rcases k with k | k
      · exact Or.inl ⟨decide_eq_true ⟨k.1, k.2.1, g⟩, by omega⟩
      · right; omega
    · right
      have := corner_far (a := a) (b := b) (h0 := dev (gb sb) b (gb sb q)) (h1 := dev (gb sb) b (pl (gb sb q) 2)) (e1 := dev (ga sa) a (pl (gb sb q) 1)) (e2 := dev (ga sa) a (gb sb q)) (by omega) (by rw [g, pp.2.2.2]; exact u1) (h0 _ (gb_lt sb q)) (e0 _ (pl_lt _ _)) (ei _ (gb_lt sb q))
      omega
  have sL := fun q p r => (sL q p r).imp_right fun k => k.imp_left fun k => of_decide_eq_true k
  have sR := fun q p r => (sR q p r).imp_right fun k => k.imp_left fun k => of_decide_eq_true k
  have z1 : ct L0 ≤ 1 := one_corner ob oa L0 (pl j 2) (pl (pl j 2) 1) fun q p r => ⟨(sL q p r).2.1.1, (sL q p r).2.1.2.1, (sL q p r).2.1.2.2, by rw [ol_iff (sL q p r).1, (sL q p r).2.1.2.2]⟩
  have z2 : ct R0 ≤ 1 := one_corner ob.rev oa.rev R0 (pl j 1) (pl (pl j 1) 1) fun q p r => ⟨(sR q p r).2.1.1, (sR q p r).2.1.2.1, (sR q p r).2.1.2.2, by rw [or_iff (sR q p r).1, (sR q p r).2.1.2.2]⟩
  have w1 := Int.mul_le_mul_of_nonneg_left z1 (by omega : 0 ≤ (a : Int) - 1)
  have w2 := Int.mul_le_mul_of_nonneg_left z2 (by omega : 0 ≤ (a : Int) - 1)
  have x1 : (1 - (a : Int)) * ct L0 = -(((a : Int) - 1) * ct L0) := by grind
  have x2 : (1 - (a : Int)) * ct R0 = -(((a : Int) - 1) * ct R0) := by grind
  rw [x1, Int.zero_mul] at vL
  rw [x2, Int.zero_mul] at vR
  omega

/-- **Two vertices are missing in one group of each part.** -/
theorem Few.reduce_both (h : Few C L a b D sb sa) (z : Nums C L a b s s') (hC : 1 ≤ C) (hab : a ≤ b) (hm2 : 3 * a ≤ m + 2) (hn2 : 3 * b ≤ n + 2)
    {i j : Nat} (hi : i < 3) (hj : j < 3) (ei : dev (ga sa) a i = -2) (ej : dev (gb sb) b j = -2) : tri a (3 * a - m) * tri b (3 * b - n) ≤ 4 * crossings D := by
  have sm := z.small hC
  have hL := z.L1
  have q1 := z.s1
  have q2 := z.s1'
  have z5 := z.z5
  have t := h.near.total_few hm2 hn2 h.hX h.hY h.hM h.hI
  have c := h.near.both_cost hL hm2 hn2 (by omega) (by omega) h.hX h.hY h.hI hi hj ei ej
  have e2 := fun j (hj : j < 3) => dev_two h.near.ga_lt h.hX hm2 hj
  have e0 := fun j (hj : j < 3) => dev_neg h.hX hj
  have h2 := fun j (hj : j < 3) => dev_two (gb_lt sb) h.hY hn2 hj
  have h0 := fun j (hj : j < 3) => dev_neg h.hY hj
  have v1 := edges_ge (OL (gb sb) (ga sa) (off D sb sa)) (GL a b D sb sa) (v := -((a : Int) + b + 1)) fun q p r => by
    have k := corner_low (a := a) (b := b) (by omega) (by omega) (h0 _ (gb_lt sb q)) (h0 _ (pl_lt (gb sb q) 1)) (h2 _ (pl_lt (gb sb q) 1)) (e0 _ (pl_lt (gb sb q) 1)) (e0 _ (pl_lt (gb sb q) 2)) (e2 _ (pl_lt (gb sb q) 2))
    rcases h.near.GL_ge hL hm2 hn2 (by omega) (by omega) h.hX h.hY (by omega) (by omega) z.sa z.sb (G := 0) (by omega) (by omega) (by omega) (by omega) (by omega) q p r with x | x <;> omega
  have v2 := edges_ge (OR (gb sb) (ga sa) (off D sb sa)) (GR a b D sb sa) (v := -((a : Int) + b + 1)) fun q p r => by
    have k := corner_low (a := a) (b := b) (by omega) (by omega) (h0 _ (gb_lt sb q)) (h0 _ (pl_lt (gb sb q) 2)) (h2 _ (pl_lt (gb sb q) 2)) (e0 _ (pl_lt (gb sb q) 1)) (e0 _ (gb_lt sb q)) (e2 _ (gb_lt sb q))
    rcases h.near.GR_ge hL hm2 hn2 (by omega) (by omega) h.hX h.hY (by omega) (by omega) z.sa z.sb (G := 0) (by omega) (by omega) (by omega) (by omega) (by omega) q p r with x | x <;> omega
  have u := Int.mul_le_mul_of_nonneg_left (by rw [ct_types]; exact h.hM : ct (OL (gb sb) (ga sa) (off D sb sa)) + ct (OR (gb sb) (ga sa) (off D sb sa)) ≤ C) (by omega : 0 ≤ (a : Int) + b + 1)
  rw [Int.neg_mul] at v1 v2
  rw [Int.mul_add] at u
  have p1 : (a : Int) * a ≤ a * b := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have p2 : (a : Int) * b ≤ b * b := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have sl := slack_nonneg (D := D) h.hX h.hY
  have K0 := KC_pos (by omega : 0 ≤ C)
  rcases c with c | c | c <;> omega

/-- the terms that do not depend on `a` and `b` are small -/
theorem small_terms {C s k l : Int} (hk : 0 ≤ k) (hl : 0 ≤ l) (h : k + l ≤ C) (hs : 1 ≤ s) :
    0 ≤ k * l ∧ k * l + k + l ≤ (C + 1) * (C + 1) ∧ 0 ≤ k * k - k ∧ 0 ≤ l * l - l ∧ 0 ≤ s * (k * k - k + (l * l - l)) ∧ s * (k * k - k + (l * l - l)) ≤ s * ((C + 1) * (C + 1)) := by
  have sq : ∀ x : Int, 0 ≤ x → 0 ≤ x * x - x := fun x _ => by
    have := mul_succ_nonneg (x - 1); grind
  have p1 := Int.mul_nonneg hk hl
  have p2 := sq k hk
  have p3 := sq l hl
  have p4 := Int.mul_le_mul (by omega : k + l + 1 ≤ C + 1) (by omega : k + l + 1 ≤ C + 1) (by omega) (by omega)
  have p5 : (k + l + 1) * (k + l + 1) = k * k + l * l + 2 * (k * l) + 2 * k + 2 * l + 1 := by grind
  exact ⟨p1, by omega, p2, p3, Int.mul_nonneg (by omega) (by omega), Int.mul_le_mul_of_nonneg_left (by omega) (by omega)⟩

/-- **The choice of `k` and `l`.** At the two corners there are `k` and `l` wrong edges with the value `V` or more, and there are `e` other wrong edges with the value `δ` or more. -/
theorem choose_num {m n a b k l e : Nat} {C s s' T c V β : Int} (hC : 1 ≤ C) (hm : m + 2 = 3 * a) (hn : n ≤ 3 * b) (hn2 : 3 * b ≤ n + 2) (r : 31 * a ≤ 20 * b) (z1 : 2000 * (s * ((C + 1) * (C + 1))) ≤ a) (z2 : 2000 * s' ≤ a) (z3 : 1000 * KC C ≤ a)
    (z4 : 100000 * ((C + 1) * (C + 1)) ≤ a) (hs : 1 ≤ s) (hC2 : (k : Int) + l + e ≤ C) (hV : V = -b + a * (1 - β) + 2 * β - 1) (hβ : β = 0 ∨ β = 1) (hβ' : n = 3 * b → β = 0)
    (h : T + 2 * (2 * (V * k) + (2 * a - 1 - s) * (k * k - k) + 2 * (V * l) + (2 * a - 1 - s) * (l * l - l) + 2 * ((b - 4 - s') * e)) + 4 ≤ 4 * c + KC C)
    (g : 1 ≤ e ∨ (β = 0 ∧ n ≠ 3 * b)) : ∃ k' l' : Nat, T ≤ 4 * c + 4 * w m n k' l' := by
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := small_terms (C := C) (s := s) (by omega : 0 ≤ (k : Int)) (by omega : 0 ≤ (l : Int)) (by omega) hs
  have K0 := KC_pos (by omega : 0 ≤ C)
  have x1 : (2 * (a : Int) - 1 - s) * (k * k - k) + (2 * a - 1 - s) * (l * l - l) = 2 * (a * (k * k - k)) + 2 * (a * (l * l - l)) - (k * k - k + (l * l - l)) - s * (k * k - k + (l * l - l)) := by grind
  have x2 : 1 ≤ e → (b : Int) - 4 - s' ≤ (b - 4 - s') * e := fun g => by
    have := Int.mul_le_mul_of_nonneg_left (by omega : (1 : Int) ≤ e) (by omega : 0 ≤ (b : Int) - 4 - s'); omega
  have x2' : 0 ≤ ((b : Int) - 4 - s') * e := Int.mul_nonneg (by omega) (by omega)
  have w0 := fun k l => w_low (m := m) (n := n) (b := b) hm k l
  have wk := w0 k l
  have y1 : (b : Int) * (k + l) = b * k + b * l := Int.mul_add _ _ _
  have y2 : ((b : Int) - 1) * (k + l) = b * k + b * l - k - l := by grind
  have y3 : ((a : Int) - 1) * (k * k + l * l) = a * (k * k - k) + a * (l * l - l) + a * k + a * l - (k * k + l * l) := by grind
  have y4 : ((a : Int) - 1) * (k * k - k + l * l - l) = a * (k * k - k) + a * (l * l - l) - (k * k - k + (l * l - l)) := by grind
  have y5 : ((a : Int) - 1) * (k * k - k + l * l) = a * (k * k - k) + a * (l * l - l) + a * l - (k * k - k + l * l) := by grind
  rw [y1, y2, y3, y4, y5] at wk
  have m1 : 1 ≤ k → (a : Int) ≤ a * k := fun g => by
    have := Int.mul_le_mul_of_nonneg_left (by omega : (1 : Int) ≤ k) (by omega : 0 ≤ (a : Int)); omega
  have m2 : 1 ≤ l → (a : Int) ≤ a * l := fun g => by
    have := Int.mul_le_mul_of_nonneg_left (by omega : (1 : Int) ≤ l) (by omega : 0 ≤ (a : Int)); omega
  have m3 : 2 ≤ l → 2 * (a : Int) ≤ a * l := fun g => by
    have := Int.mul_le_mul_of_nonneg_left (by omega : (2 : Int) ≤ l) (by omega : 0 ≤ (a : Int)); omega
  have m0 : 0 ≤ (a : Int) * k ∧ 0 ≤ (a : Int) * l := ⟨Int.mul_nonneg (by omega) (by omega), Int.mul_nonneg (by omega) (by omega)⟩
  rcases hβ with hβ | hβ
  · -- no vertex is missing in `B_{c+2}`
    have v1 : V * k + V * l = -(b * k + b * l) + (a * k + a * l) - k - l := by rw [hV, hβ]; grind
    rcases (by omega : n = 3 * b ∨ n + 1 = 3 * b ∨ n + 2 = 3 * b) with hn0 | hn0 | hn0
    · refine ⟨k, l, ?_⟩
      have := wk.1 hn0
      have := x2 (by omega)
      omega
    · rcases (by omega : (k = 0 ∧ l = 0) ∨ 1 ≤ k ∨ 1 ≤ l) with ⟨rfl, rfl⟩ | g' | g'
      · refine ⟨1, 0, ?_⟩
        have := w_one (n := n) hm hn hn2
        simp only [Int.ofNat_zero, Int.mul_zero] at *
        omega
      · refine ⟨k, l, ?_⟩
        have := wk.2.1 hn0
        have := m1 g'
        omega
      · refine ⟨k, l, ?_⟩
        have := wk.2.1 hn0
        have := m2 g'
        omega
    · rcases (by omega : (k = 0 ∧ l = 0) ∨ 1 ≤ k ∨ (k = 0 ∧ 1 ≤ l)) with ⟨rfl, rfl⟩ | g' | ⟨rfl, g'⟩
      · refine ⟨1, 0, ?_⟩
        have := w_one (n := n) hm hn hn2
        simp only [Int.ofNat_zero, Int.mul_zero] at *
        omega
      · refine ⟨k, l, ?_⟩
        have := wk.2.2 hn0
        have := m1 g'
        omega
      · refine ⟨l, 0, ?_⟩
        have k1 := (w0 l 0).2.2 hn0
        have := m2 g'
        have k2 : ((b : Int) - 1) * (l + (0 : Nat)) - (a - 1) * (l * l - l + (0 : Nat) * (0 : Nat)) - l * (0 : Nat) = b * l - l - (a * (l * l - l)) + (l * l - l) := by grind
        rw [k2] at k1
        simp only [Int.ofNat_zero, Int.mul_zero, Int.zero_mul] at *
        omega
  · -- one vertex is missing in `B_{c+2}`, and there is another wrong edge
    have v1 : V * k + V * l = -(b * k + b * l) + k + l := by rw [hV, hβ]; grind
    have d := x2 (by omega)
    rcases (by omega : n + 1 = 3 * b ∨ n + 2 = 3 * b) with hn0 | hn0
    · refine ⟨k, l, ?_⟩
      have := wk.2.1 hn0
      omega
    · rcases (by omega : l = 0 ∨ l = 1 ∨ 2 ≤ l) with rfl | rfl | g'
      · refine ⟨k, 0, ?_⟩
        have := wk.2.2 hn0
        simp only [Int.ofNat_zero, Int.mul_zero] at *
        omega
      · refine ⟨k, 1, ?_⟩
        have := wk.2.2 hn0
        simp only [Int.ofNat_one, Int.mul_one] at *
        omega
      · refine ⟨k, l - 1, ?_⟩
        have k1 := (w0 k (l - 1)).2.2 hn0
        have := m3 g'
        have k2 : ((l - 1 : Nat) : Int) = l - 1 := by omega
        have k3 : ((b : Int) - 1) * (k + (l - 1)) - (a - 1) * (k * k - k + (l - 1) * (l - 1)) - k * (l - 1) =
            b * k + b * l - b - k - l + 1 - (a * (k * k - k) + a * (l * l - l) - a * l + a) + (k * k - k + (l * l - l) - l + 1) - k * l + k := by grind
        rw [k2, k3] at k1
        omega

/-- **Two vertices are missing in one group of the first part**, and in no group of the second part. -/
theorem Few.reduce_a (h : Few C L a b D sb sa) (z : Nums C L a b s s') (hC : 1 ≤ C) (hm : m + 2 = 3 * a) (hn : n ≤ 3 * b) (hn2 : 3 * b ≤ n + 2) (r : 31 * a ≤ 20 * b)
    {c : Nat} (hc : c < 3) (t0 : dev (ga sa) a c = -2) (hu : ∀ j, j < 3 → -1 ≤ dev (gb sb) b j) :
    (∃ k l : Nat, tri a (3 * a - m) * tri b (3 * b - n) ≤ 4 * (crossings D : Int) + 4 * w m n k l) ∨ ∃ (c : Nat) (μ τ β : Int), Main C L a b D sb sa c μ τ β := by
  have sm := z.small hC
  have hL := z.L1
  have q1 := z.s1
  have q2 := z.s1'
  have pp := pl_12 hc
  have c1 := pl_lt c 1
  have c2 := pl_lt c 2
  have ob := ord_b (D := D) h.near.rb
  have oa := ord_a (D := D) h.near.ra
  have sX := rot3 (dev (ga sa) a) hc
  rw [dev_sum h.near.ga_lt a] at sX
  have sY := rot3 (dev (gb sb) b) hc
  rw [dev_sum (gb_lt sb) b] at sY
  have ej' := fun j (hj : j < 3) => dev_neg h.hX hj
  have hj' := fun j (hj : j < 3) => dev_neg h.hY hj
  have t1 : dev (ga sa) a (pl c 1) = 0 := by have := ej' _ c1; have := ej' _ c2; omega
  have t2 : dev (ga sa) a (pl c 2) = 0 := by have := ej' _ c1; have := ej' _ c2; omega
  have v0 := hu _ hc
  have v1 := hu _ c1
  have v2 := hu _ c2
  have w0 := hj' _ hc
  have w1 := hj' _ c1
  have w2 := hj' _ c2
  have three : ∀ q : Fin n, gb sb q = c ∨ gb sb q = pl c 1 ∨ gb sb q = pl c 2 := fun q => by
    have := gb_lt sb q
    have : pl c 1 = (c + 1) % 3 := rfl
    have : pl c 2 = (c + 2) % 3 := rfl
    omega
  obtain ⟨β, hβ⟩ : ∃ β : Int, β = -dev (gb sb) b (pl c 2) := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : Int, V = -b + a * (1 - β) + 2 * β - 1 := ⟨_, rfl⟩
  have hV2 : -(b : Int) - 1 ≤ V := by
    have := Int.mul_nonneg (by omega : 0 ≤ (a : Int)) (by omega : 0 ≤ 1 - β); omega
  have eL := h.near.GL_ge hL (by omega) (by omega) (by omega) (by omega) h.hX h.hY (by omega) (by omega) z.sa z.sb (G := 0) (by omega) (by omega) (by omega) (by omega) (by omega)
  have eR := h.near.GR_ge hL (by omega) (by omega) (by omega) (by omega) h.hX h.hY (by omega) (by omega) z.sa z.sb (G := 0) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨k, e1, hk, zL, vL⟩ := corner_sum ob oa (OL (gb sb) (ga sa) (off D sb sa)) (GL a b D sb sa) (pl c 1) (pl c 2) (V := V) (t := 2 * a - 1 - s) (δ := b - 4 - s') (by omega) fun q p r => by
    have ip := ol_iff r
    have k := eL q p r
    have cV : gb sb q = pl c 1 → corner a b (dev (gb sb) b (gb sb q)) (dev (gb sb) b (pl (gb sb q) 1)) (dev (ga sa) a (pl (gb sb q) 1)) (dev (ga sa) a (pl (gb sb q) 2)) = V := fun g => by
      rw [g, pp.1, pp.2.1, corner_eq, t0, t2, hV, hβ]; grind
    rcases three q with g | g | g
    · right
      have := corner_b (a := a) (b := b) (h0 := dev (gb sb) b (gb sb q)) (h1 := dev (gb sb) b (pl (gb sb q) 1)) (e1 := dev (ga sa) a (pl (gb sb q) 1)) (e2 := dev (ga sa) a (pl (gb sb q) 2)) (by omega) (hu _ (pl_lt _ _)) (hj' _ (gb_lt sb q)) (ej' _ (pl_lt _ _)) (by rw [g]; exact t2)
      omega
    · have cV := cV g
      by_cases lp : lf (LA D sa) p = 0
      · left
        refine ⟨g, by rw [ip, g, pp.1], lp, ?_⟩
        rw [← cV]; exact h.near.GL_first hL (by omega) (by omega) z.sa r (by rw [g]; exact t1) lp
      · right
        have := h.near.GL_next hL (by omega) (by omega) (by omega) (by omega) h.hX h.hY z.sa z.sb (by omega) (by omega) r (by have := lf_nonneg (R := LA D sa) p; omega)
        omega
    · right
      have := corner_b (a := a) (b := b) (h0 := dev (gb sb) b (gb sb q)) (h1 := dev (gb sb) b (pl (gb sb q) 1)) (e1 := dev (ga sa) a (pl (gb sb q) 1)) (e2 := dev (ga sa) a (pl (gb sb q) 2)) (by omega) (hu _ (pl_lt _ _)) (hj' _ (gb_lt sb q)) (ej' _ (pl_lt _ _)) (by rw [g, pp.2.2.2]; exact t1)
      omega
  obtain ⟨l, e2, hl, zR, vR⟩ := corner_sum ob.rev oa.rev (OR (gb sb) (ga sa) (off D sb sa)) (GR a b D sb sa) c (pl c 1) (V := V) (t := 2 * a - 1 - s) (δ := b - 4 - s') (by omega) fun q p r => by
    have ip := or_iff r
    have k := eR q p r
    have cV : gb sb q = c → corner a b (dev (gb sb) b (gb sb q)) (dev (gb sb) b (pl (gb sb q) 2)) (dev (ga sa) a (pl (gb sb q) 1)) (dev (ga sa) a (gb sb q)) = V := fun g => by
      rw [g, corner_eq, t0, t1, hV, hβ]; grind
    rcases three q with g | g | g
    · have cV := cV g
      by_cases lp : rg (LA D sa) p = 0
      · left
        refine ⟨g, by rw [ip, g], lp, ?_⟩
        rw [← cV]; exact h.near.GR_first hL (by omega) (by omega) z.sa r (by rw [g]; exact t2) lp
      · right
        have := h.near.GR_next hL (by omega) (by omega) (by omega) (by omega) h.hX h.hY z.sa z.sb (by omega) (by omega) r (by have := rg_nonneg (R := LA D sa) p; omega)
        omega
    · right
      have := corner_b (a := a) (b := b) (h0 := dev (gb sb) b (gb sb q)) (h1 := dev (gb sb) b (pl (gb sb q) 2)) (e1 := dev (ga sa) a (pl (gb sb q) 1)) (e2 := dev (ga sa) a (gb sb q)) (by omega) (hu _ (pl_lt _ _)) (hj' _ (gb_lt sb q)) (ej' _ (pl_lt _ _)) (by rw [g]; exact t1)
      omega
    · right
      have := corner_b (a := a) (b := b) (h0 := dev (gb sb) b (gb sb q)) (h1 := dev (gb sb) b (pl (gb sb q) 2)) (e1 := dev (ga sa) a (pl (gb sb q) 1)) (e2 := dev (ga sa) a (gb sb q)) (by omega) (hu _ (pl_lt _ _)) (hj' _ (gb_lt sb q)) (ej' _ (pl_lt _ _)) (by rw [g]; exact t2)
      omega
  by_cases g : e1 + e2 = 0 ∧ (β = 1 ∨ n = 3 * b)
  · refine Or.inr ⟨c, -dev (gb sb) b c, -dev (gb sb) b (pl c 1), β, h, hc, t0, t1, t2, by omega, by omega, by omega, by omega, by omega, by omega, zL (by omega), zR (by omega)⟩
  · left
    have M := h.hM
    rw [← ct_types] at M
    have t := h.near.total_few (by omega) hn2 h.hX h.hY h.hM h.hI
    have sl := slack_nonneg (D := D) h.hX h.hY
    have d : ((b : Int) - 4 - s') * ((e1 + e2 : Nat) : Int) = (b - 4 - s') * e1 + (b - 4 - s') * e2 := by rw [Int.natCast_add, Int.mul_add]
    exact choose_num (k := k) (l := l) (e := e1 + e2) hC hm hn hn2 r z.z1 sm.2.1 z.z3 z.z4 q1 (by omega) hV (by omega) (by omega) (by rw [d]; omega) (by omega)

/-- **The reduction to the main case.** -/
theorem Few.reduce (h : Few C L a b D sb sa) (z : Big C L a b) (hm : m + 2 = 3 * a) (hn : n ≤ 3 * b) (hn2 : 3 * b ≤ n + 2) (r : 31 * a ≤ 20 * b) :
    (∃ k l : Nat, tri a (3 * a - m) * tri b (3 * b - n) ≤ 4 * (crossings D : Int) + 4 * w m n k l) ∨ ∃ (c : Nat) (μ τ β : Int), Main C L a b D sb sa c μ τ β := by
  have hC := z.hC
  have hab := z.hab
  obtain ⟨s, s', z⟩ := z.nums
  have z3 := z.z3
  have sm := z.small hC
  have two : (∀ j, j < 3 → -1 ≤ dev (gb sb) b j) ∨ (n + 2 = 3 * b ∧ ∃ j, j < 3 ∧ dev (gb sb) b j = -2 ∧ dev (gb sb) b (pl j 1) = 0 ∧ dev (gb sb) b (pl j 2) = 0) := by
    by_cases g : n + 2 = 3 * b
    · exact (dev_cases (gb_lt sb) h.hY g).imp_right fun k => ⟨g, k⟩
    · exact Or.inl fun j hj => dev_one (gb_lt sb) h.hY (by omega) hj
  rcases dev_cases h.near.ga_lt h.hX hm with d1 | ⟨i, hi, d1, _⟩ <;> rcases two with d2 | ⟨n1, j, hj, d2, d3, d4⟩
  · left
    refine ⟨1, 0, ?_⟩
    have := h.reduce_none z hC hab (by omega) hn2 d1 d2
    have := w_one (n := n) hm hn hn2
    omega
  · left
    refine ⟨1, 1, ?_⟩
    have := h.reduce_b z hC hab (by omega) hn2 d1 hj d2 d3 d4
    have := w_one_one (n := n) hm n1
    omega
  · exact h.reduce_a z hC hm hn hn2 r hi d1 d2
  · left
    refine ⟨0, 0, ?_⟩
    have := h.reduce_both z hC hab (by omega) hn2 hi hj d1 d2
    rw [w_zero]; omega
end
end BookCrossing.Stable
