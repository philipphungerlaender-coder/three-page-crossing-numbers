import BookCrossing.Flag.Config
/-! Sums over all triples of vertices in both parts. The three kinds of terms are sums of squares and have nonnegative sums. -/
namespace BookCrossing.Flag
open BookCrossing BookCrossing.Num

/-- sum over all triples -/
def S3 {α : Type} (L : List α) (F : α → α → α → Int) : Int := lsum (fun a => lsum (fun b => lsum (fun c => F a b c) L) L) L

section
variable {α : Type} (L : List α)
theorem S3_ext {F K : α → α → α → Int} (h : ∀ a b c, F a b c = K a b c) : S3 L F = S3 L K := by simp only [S3, h]
theorem S3_add (F K : α → α → α → Int) : S3 L (fun a b c => F a b c + K a b c) = S3 L F + S3 L K := by simp only [S3, lsum_add]
theorem S3_smul (r : Int) (F : α → α → α → Int) : S3 L (fun a b c => r * F a b c) = r * S3 L F := by simp only [S3, lsum_smul]
theorem S3_sub (F K : α → α → α → Int) : S3 L (fun a b c => F a b c - K a b c) = S3 L F - S3 L K := by
  have h1 := S3_add L F fun a b c => (-1) * K a b c
  rw [S3_smul] at h1
  rw [S3_ext L (fun a b c => show F a b c - K a b c = F a b c + (-1) * K a b c by omega), h1]; omega
theorem S3_mono {F K : α → α → α → Int} (h : ∀ a b c, F a b c ≤ K a b c) : S3 L F ≤ S3 L K :=
  lsum_mono fun a _ => lsum_mono fun b _ => lsum_mono fun c _ => h a b c
theorem S3_nonneg {F : α → α → α → Int} (h : ∀ a b c, 0 ≤ F a b c) : 0 ≤ S3 L F := by
  have h1 := S3_mono L (F := fun _ _ _ => 0) h
  have h2 : S3 L (fun _ _ _ => (0 : Int)) = 0 := by simp only [S3, lsum_const]; simp
  omega
theorem S3_const (r : Int) : S3 L (fun _ _ _ => r) = r * ((L.length : Int) * L.length * L.length) := by
  simp only [S3, lsum_const]; grind
theorem S3_swap23 (F : α → α → α → Int) : S3 L (fun a b c => F a c b) = S3 L F := by
  simp only [S3]
  exact lsum_ext (fun a => lsum_comm (fun b c => F a c b) L L) L
theorem S3_swap12 (F : α → α → α → Int) : S3 L (fun a b c => F b a c) = S3 L F := by
  simp only [S3]
  exact lsum_comm (fun a b => lsum (fun c => F b a c) L) L L
theorem S3_sym3 (F : α → α → α → Int) : S3 L (sym3 F) = 6 * S3 L F := by
  have h1 := S3_swap23 L F
  have h2 := S3_swap12 L F
  have h3 : S3 L (fun a b c => F b c a) = S3 L F := (S3_swap12 L fun a b c => F a c b).trans h1
  have h4 : S3 L (fun a b c => F c a b) = S3 L F := (S3_swap23 L fun a b c => F b a c).trans h2
  have h5 : S3 L (fun a b c => F c b a) = S3 L F := (S3_swap23 L fun a b c => F b c a).trans h3
  show S3 L (fun a b c => F a b c + F a c b + (F b a c + F b c a) + (F c a b + F c b a)) = _
  rw [S3_add L (fun a b c => F a b c + F a c b + (F b a c + F b c a)) (fun a b c => F c a b + F c b a), S3_add L (fun a b c => F a b c + F a c b) (fun a b c => F b a c + F b c a),
    S3_add L (fun a b c => F a b c) (fun a b c => F a c b), S3_add L (fun a b c => F b a c) (fun a b c => F b c a), S3_add L (fun a b c => F c a b) (fun a b c => F c b a), h1, h2, h3, h4, h5]
  show S3 L F + S3 L F + _ + _ = _
  omega
theorem S3_lsum {β : Type} (L' : List β) (F : α → α → α → β → Int) : S3 L (fun a b c => lsum (F a b c) L') = lsum (fun d => S3 L fun a b c => F a b c d) L' := by
  simp only [S3]
  rw [← lsum_comm (fun a d => lsum (fun b => lsum (fun c => F a b c d) L) L)]
  refine lsum_ext (fun a => ?_) L
  rw [← lsum_comm (fun b d => lsum (fun c => F a b c d) L)]
  refine lsum_ext (fun b => ?_) L
  rw [← lsum_comm (fun c d => F a b c d)]
end
theorem S3_comm {α β : Type} (L : List α) (L' : List β) (F : α → α → α → β → β → β → Int) :
    S3 L (fun a b c => S3 L' (F a b c)) = S3 L' fun a' b' c' => S3 L fun a b c => F a b c a' b' c' := by
  show S3 L (fun a b c => lsum (fun a' => lsum (fun b' => lsum (fun c' => F a b c a' b' c') L') L') L') = lsum (fun a' => lsum (fun b' => lsum (fun c' => S3 L fun a b c => F a b c a' b' c') L') L') L'
  rw [S3_lsum L L' fun a b c a' => lsum (fun b' => lsum (fun c' => F a b c a' b' c') L') L']
  refine lsum_ext (fun a' => ?_) L'
  rw [S3_lsum L L' fun a b c b' => lsum (fun c' => F a b c a' b' c') L']
  refine lsum_ext (fun b' => ?_) L'
  rw [S3_lsum L L' fun a b c c' => F a b c a' b' c']

/-- sum over all quadruples -/
def S4 {α : Type} (L : List α) (F : α → α → α → α → Int) : Int := lsum (fun a => S3 L (F a)) L

section
variable {α : Type} (L : List α)
theorem S4_ext {F K : α → α → α → α → Int} (h : ∀ a b c d, F a b c d = K a b c d) : S4 L F = S4 L K := lsum_ext (fun a => S3_ext L (h a)) L
theorem S4_add (F K : α → α → α → α → Int) : S4 L (fun a b c d => F a b c d + K a b c d) = S4 L F + S4 L K := by simp only [S4, S3_add, lsum_add]
theorem S4_smul (r : Int) (F : α → α → α → α → Int) : S4 L (fun a b c d => r * F a b c d) = r * S4 L F := by simp only [S4, S3_smul, lsum_smul]
theorem S4_sub (F K : α → α → α → α → Int) : S4 L (fun a b c d => F a b c d - K a b c d) = S4 L F - S4 L K := by
  have h1 := S4_add L F fun a b c d => (-1) * K a b c d
  rw [S4_smul] at h1
  rw [S4_ext L (fun a b c d => show F a b c d - K a b c d = F a b c d + (-1) * K a b c d by omega), h1]; omega
theorem S4_nonneg {F : α → α → α → α → Int} (h : ∀ a b c d, 0 ≤ F a b c d) : 0 ≤ S4 L F := by
  have h1 := lsum_mono (F := fun _ => 0) (L := L) fun a _ => S3_nonneg L (h a)
  rw [lsum_const] at h1
  show 0 ≤ lsum (fun a => S3 L (F a)) L
  omega
theorem S4_const (r : Int) : S4 L (fun _ _ _ _ => r) = r * ((L.length : Int) * L.length * L.length * L.length) := by
  simp only [S4, S3_const, lsum_const]; grind
theorem S4_swap12 (F : α → α → α → α → Int) : S4 L (fun a b c d => F b a c d) = S4 L F := by
  simp only [S4, S3]
  exact lsum_comm (fun a b => lsum (fun c => lsum (fun d => F b a c d) L) L) L L
theorem S4_swap23 (F : α → α → α → α → Int) : S4 L (fun a b c d => F a c b d) = S4 L F := lsum_ext (fun a => S3_swap12 L (F a)) L
theorem S4_swap34 (F : α → α → α → α → Int) : S4 L (fun a b c d => F a b d c) = S4 L F := lsum_ext (fun a => S3_swap23 L (F a)) L
theorem S4_sym4 (F : α → α → α → α → Int) : S4 L (sym4 F) = 24 * S4 L F := by
  have h1 : ∀ K : α → α → α → α → Int, S4 L (fun a b c d => sym3 (K a) b c d) = 6 * S4 L K := by
    intro K
    show lsum (fun a => S3 L (sym3 (K a))) L = 6 * lsum (fun a => S3 L (K a)) L
    rw [lsum_ext fun a => S3_sym3 L (K a), lsum_smul]
  have h2 : S4 L (fun a b c d => sym3 (F b) a c d) = 6 * S4 L F := (S4_swap12 L fun a b c d => sym3 (F a) b c d).trans (h1 F)
  have h3 : S4 L (fun a b c d => sym3 (F c) a b d) = 6 * S4 L F := (S4_swap23 L fun a b c d => sym3 (F b) a c d).trans h2
  have h4 : S4 L (fun a b c d => sym3 (F d) a b c) = 6 * S4 L F := (S4_swap34 L fun a b c d => sym3 (F c) a b d).trans h3
  show S4 L (fun a b c d => sym3 (F a) b c d + sym3 (F b) a c d + (sym3 (F c) a b d + sym3 (F d) a b c)) = _
  rw [S4_add L (fun a b c d => sym3 (F a) b c d + sym3 (F b) a c d) (fun a b c d => sym3 (F c) a b d + sym3 (F d) a b c), S4_add L (fun a b c d => sym3 (F a) b c d) (fun a b c d => sym3 (F b) a c d),
    S4_add L (fun a b c d => sym3 (F c) a b d) (fun a b c d => sym3 (F d) a b c), h1, h2, h3, h4]
  omega
end
theorem S3_S4_comm {α β : Type} (L : List α) (L' : List β) (F : α → α → α → β → β → β → β → Int) :
    S3 L (fun a b c => S4 L' (F a b c)) = S4 L' fun a' b' c' d' => S3 L fun a b c => F a b c a' b' c' d' := by
  show S3 L (fun a b c => lsum (fun a' => S3 L' (F a b c a')) L') = lsum (fun a' => S3 L' fun b' c' d' => S3 L fun a b c => F a b c a' b' c' d') L'
  rw [S3_lsum L L' fun a b c a' => S3 L' (F a b c a')]
  exact lsum_ext (fun a' => S3_comm L L' fun a b c => F a b c a') L'
theorem S4_sym3_out {α β : Type} (J : List β) (F : α → α → α → β → β → β → β → Int) (a b c : α) :
    S4 J (fun u v w z => sym3 (fun i0 i1 i2 => F i0 i1 i2 u v w z) a b c) = sym3 (fun i0 i1 i2 => S4 J (F i0 i1 i2)) a b c := by
  simp only [sym3, S4_add]

/-! ## Sums of squares -/
theorem lsum_mul2 {β : Type} (u v : β → Int) (L : List β) : lsum (fun a => lsum (fun b => u a * v b) L) L = lsum u L * lsum v L := lsum_mul u v L
theorem gram {β ρ : Type} (T : List ρ) (u : ρ → β → Int) (L : List β) : 0 ≤ lsum (fun a => lsum (fun b => lsum (fun R => u R a * u R b) T) L) L := by
  induction T with
  | nil =>
    have : lsum (fun a => lsum (fun b => lsum (fun R => u R a * u R b) []) L) L = 0 := by simp only [lsum, lsum_const]; simp
    omega
  | cons R T ih =>
    have h : lsum (fun a => lsum (fun b => lsum (fun R => u R a * u R b) (R :: T)) L) L = lsum (u R) L * lsum (u R) L + lsum (fun a => lsum (fun b => lsum (fun R => u R a * u R b) T) L) L := by
      simp only [lsum]
      rw [← lsum_mul, ← lsum_add]
      exact lsum_ext (fun a => lsum_add _ _ _) _
    have := mul_self_nonneg (lsum (u R) L)
    omega
theorem gram2 {α β ρ : Type} (T : List ρ) (u : ρ → α → β → Int) (I : List α) (J : List β) :
    0 ≤ lsum (fun i => lsum (fun i' => lsum (fun j => lsum (fun j' => lsum (fun R => u R i j * u R i' j') T) J) J) I) I := by
  induction T with
  | nil =>
    have : lsum (fun i => lsum (fun i' => lsum (fun j => lsum (fun j' => lsum (fun R => u R i j * u R i' j') []) J) J) I) I = 0 := by simp only [lsum, lsum_const]; simp
    omega
  | cons R T ih =>
    have h : lsum (fun i => lsum (fun i' => lsum (fun j => lsum (fun j' => lsum (fun R => u R i j * u R i' j') (R :: T)) J) J) I) I =
        lsum (fun i => lsum (u R i) J) I * lsum (fun i => lsum (u R i) J) I + lsum (fun i => lsum (fun i' => lsum (fun j => lsum (fun j' => lsum (fun R => u R i j * u R i' j') T) J) J) I) I := by
      simp only [lsum]
      rw [← lsum_mul, ← lsum_add]
      refine lsum_ext (fun i => ?_) _
      rw [← lsum_add]
      refine lsum_ext (fun i' => ?_) _
      rw [← lsum_mul, ← lsum_add]
      exact lsum_ext (fun j => lsum_add _ _ _) _
    have := mul_self_nonneg (lsum (fun i => lsum (u R i) J) I)
    omega

section
variable {ι κ : Type} (x : ι → Nat) (y : κ → Nat) (c : ι → κ → Nat) (I : List ι) (J : List κ)
theorem lsum_nonneg {α : Type} {F : α → Int} (h : ∀ a, 0 ≤ F a) (L : List α) : 0 ≤ lsum F L := by
  have h1 := lsum_mono (F := fun _ => 0) (L := L) fun a _ => h a
  rw [lsum_const] at h1; omega
theorem T1_sum (w o : Bool) (i0 i1 i2 : ι) (j0 j1 : κ) : 0 ≤ lsum (fun j2 => lsum (fun j3 => T1 x y c w o i0 i1 i2 j0 j1 j2 j3) J) J := by
  unfold T1 t1
  generalize (bif w then y j0 else x i2) = r2
  generalize (bif w then x i2 else y j0) = r3
  cases srt o (x i0) (x i1) r2 r3 (y j1)
  · simp only [Bool.cond_false, lsum_const]; simp
  · simp only [Bool.cond_true, lsum_add]
    exact Int.add_nonneg (gram _ (fun R j => v3 _ (ent R (gap5 o (x i0) (x i1) r2 r3 (y j1) (y j))) (c i0 j) (c i1 j) (c i2 j)) J)
      (gram _ (fun R j => v3 _ (ent R (gap5 o (x i0) (x i1) r2 r3 (y j1) (y j))) (c i0 j) (c i1 j) (c i2 j)) J)
theorem T1_nonneg (w o : Bool) : 0 ≤ S3 I fun i0 i1 i2 => S4 J (T1 x y c w o i0 i1 i2) :=
  S3_nonneg I fun i0 i1 i2 => lsum_nonneg (fun j0 => lsum_nonneg (fun j1 => T1_sum x y c J w o i0 i1 i2 j0 j1) J) J
theorem T2_sum (o : Bool) (i0 : ι) (j0 j1 j2 j3 : κ) : 0 ≤ lsum (fun i1 => lsum (fun i2 => T2 x y c o i0 i1 i2 j0 j1 j2 j3) I) I := by
  unfold T2 t2
  cases srt o (x i0) (y j0) (y j1) (y j2) (y j3)
  · simp only [Bool.cond_false, lsum_const]; simp
  · simp only [Bool.cond_true, lsum_add]
    exact Int.add_nonneg (gram _ (fun R i => v4 _ (ent R (gap5 o (x i0) (y j0) (y j1) (y j2) (y j3) (x i))) (c i j0) (c i j1) (c i j2) (c i j3)) I)
      (gram _ (fun R i => v4 _ (ent R (gap5 o (x i0) (y j0) (y j1) (y j2) (y j3) (x i))) (c i j0) (c i j1) (c i j2) (c i j3)) I)
theorem T2_nonneg (o : Bool) : 0 ≤ S3 I fun i0 i1 i2 => S4 J (T2 x y c o i0 i1 i2) := by
  rw [S3_S4_comm]
  exact S4_nonneg J fun j0 j1 j2 j3 => lsum_nonneg (fun i0 => T2_sum x y c I o i0 j0 j1 j2 j3) I
theorem T3_sum (o : Bool) (i0 : ι) (j0 j1 : κ) : 0 ≤ lsum (fun i1 => lsum (fun i2 => lsum (fun j2 => lsum (fun j3 => T3 x y c o i0 i1 i2 j0 j1 j2 j3) J) J) I) I := by
  unfold T3 t3
  cases cy o (x i0) (y j0) (y j1)
  · simp only [Bool.cond_false, lsum_const]; simp
  · simp only [Bool.cond_true, lsum_add]
    exact Int.add_nonneg (gram2 _ (fun R i j => v4 _ (ent R (gap33 o (x i0) (y j0) (y j1) (x i) (y j))) (c i j0) (c i j1) (c i0 j) (c i j)) I J)
      (gram2 _ (fun R i j => v4 _ (ent R (gap33 o (x i0) (y j0) (y j1) (x i) (y j))) (c i j0) (c i j1) (c i0 j) (c i j)) I J)
theorem T3_nonneg (o : Bool) : 0 ≤ S3 I fun i0 i1 i2 => S4 J (T3 x y c o i0 i1 i2) := by
  refine lsum_nonneg (fun i0 => ?_) I
  have e : lsum (fun i1 => lsum (fun i2 => S4 J (T3 x y c o i0 i1 i2)) I) I = lsum (fun j0 => lsum (fun j1 => lsum (fun i1 => lsum (fun i2 => lsum (fun j2 => lsum (fun j3 => T3 x y c o i0 i1 i2 j0 j1 j2 j3) J) J) I) I) J) J := by
    have h1 : ∀ i1, lsum (fun i2 => S4 J (T3 x y c o i0 i1 i2)) I = lsum (fun j0 => lsum (fun j1 => lsum (fun i2 => lsum (fun j2 => lsum (fun j3 => T3 x y c o i0 i1 i2 j0 j1 j2 j3) J) J) I) J) J := by
      intro i1
      show lsum (fun i2 => lsum (fun j0 => lsum (fun j1 => lsum (fun j2 => lsum (fun j3 => T3 x y c o i0 i1 i2 j0 j1 j2 j3) J) J) J) J) I = _
      rw [lsum_comm]
      exact lsum_ext (fun j0 => lsum_comm _ _ _) J
    rw [lsum_ext h1, lsum_comm]
    exact lsum_ext (fun j0 => lsum_comm _ _ _) J
  rw [e]
  exact lsum_nonneg (fun j0 => lsum_nonneg (fun j1 => T3_sum x y c I J o i0 j0 j1) J) J
end
end BookCrossing.Flag
