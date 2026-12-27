import BookCrossing.Flag.Main
/-!
# Counting tuples of seven vertices

`Rare P`: in drawings with at most as many crossings as the construction, only a small part of all tuples of three vertices of the first and four vertices of the second part has the property `P`.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

/-! ## All orders of the arguments of a sum -/
section
variable {α : Type} (L : List α)
theorem s3_012 (F : α → α → α → Int) : S3 L (fun a b c => F a b c) = S3 L F := rfl
theorem s3_102 (F : α → α → α → Int) : S3 L (fun a b c => F b a c) = S3 L F := (S3_swap12 L fun a b c => F a b c).trans (s3_012 L F)
theorem s3_021 (F : α → α → α → Int) : S3 L (fun a b c => F a c b) = S3 L F := (S3_swap23 L fun a b c => F a b c).trans (s3_012 L F)
theorem s3_201 (F : α → α → α → Int) : S3 L (fun a b c => F c a b) = S3 L F := (S3_swap23 L fun a b c => F b a c).trans (s3_102 L F)
theorem s3_120 (F : α → α → α → Int) : S3 L (fun a b c => F b c a) = S3 L F := (S3_swap12 L fun a b c => F a c b).trans (s3_021 L F)
theorem s3_210 (F : α → α → α → Int) : S3 L (fun a b c => F c b a) = S3 L F := (S3_swap12 L fun a b c => F c a b).trans (s3_201 L F)
theorem s4_0123 (F : α → α → α → α → Int) : S4 L (fun a b c d => F a b c d) = S4 L F := rfl
theorem s4_1023 (F : α → α → α → α → Int) : S4 L (fun a b c d => F b a c d) = S4 L F := (S4_swap12 L fun a b c d => F a b c d).trans (s4_0123 L F)
theorem s4_0213 (F : α → α → α → α → Int) : S4 L (fun a b c d => F a c b d) = S4 L F := (S4_swap23 L fun a b c d => F a b c d).trans (s4_0123 L F)
theorem s4_0132 (F : α → α → α → α → Int) : S4 L (fun a b c d => F a b d c) = S4 L F := (S4_swap34 L fun a b c d => F a b c d).trans (s4_0123 L F)
theorem s4_2013 (F : α → α → α → α → Int) : S4 L (fun a b c d => F c a b d) = S4 L F := (S4_swap23 L fun a b c d => F b a c d).trans (s4_1023 L F)
theorem s4_1032 (F : α → α → α → α → Int) : S4 L (fun a b c d => F b a d c) = S4 L F := (S4_swap34 L fun a b c d => F b a c d).trans (s4_1023 L F)
theorem s4_1203 (F : α → α → α → α → Int) : S4 L (fun a b c d => F b c a d) = S4 L F := (S4_swap12 L fun a b c d => F a c b d).trans (s4_0213 L F)
theorem s4_0312 (F : α → α → α → α → Int) : S4 L (fun a b c d => F a d b c) = S4 L F := (S4_swap34 L fun a b c d => F a c b d).trans (s4_0213 L F)
theorem s4_0231 (F : α → α → α → α → Int) : S4 L (fun a b c d => F a c d b) = S4 L F := (S4_swap23 L fun a b c d => F a b d c).trans (s4_0132 L F)
theorem s4_2103 (F : α → α → α → α → Int) : S4 L (fun a b c d => F c b a d) = S4 L F := (S4_swap12 L fun a b c d => F c a b d).trans (s4_2013 L F)
theorem s4_3012 (F : α → α → α → α → Int) : S4 L (fun a b c d => F d a b c) = S4 L F := (S4_swap34 L fun a b c d => F c a b d).trans (s4_2013 L F)
theorem s4_2031 (F : α → α → α → α → Int) : S4 L (fun a b c d => F c a d b) = S4 L F := (S4_swap23 L fun a b c d => F b a d c).trans (s4_1032 L F)
theorem s4_1302 (F : α → α → α → α → Int) : S4 L (fun a b c d => F b d a c) = S4 L F := (S4_swap34 L fun a b c d => F b c a d).trans (s4_1203 L F)
theorem s4_0321 (F : α → α → α → α → Int) : S4 L (fun a b c d => F a d c b) = S4 L F := (S4_swap23 L fun a b c d => F a d b c).trans (s4_0312 L F)
theorem s4_1230 (F : α → α → α → α → Int) : S4 L (fun a b c d => F b c d a) = S4 L F := (S4_swap12 L fun a b c d => F a c d b).trans (s4_0231 L F)
theorem s4_3102 (F : α → α → α → α → Int) : S4 L (fun a b c d => F d b a c) = S4 L F := (S4_swap34 L fun a b c d => F c b a d).trans (s4_2103 L F)
theorem s4_3021 (F : α → α → α → α → Int) : S4 L (fun a b c d => F d a c b) = S4 L F := (S4_swap23 L fun a b c d => F d a b c).trans (s4_3012 L F)
theorem s4_2130 (F : α → α → α → α → Int) : S4 L (fun a b c d => F c b d a) = S4 L F := (S4_swap12 L fun a b c d => F c a d b).trans (s4_2031 L F)
theorem s4_2301 (F : α → α → α → α → Int) : S4 L (fun a b c d => F c d a b) = S4 L F := (S4_swap23 L fun a b c d => F b d a c).trans (s4_1302 L F)
theorem s4_1320 (F : α → α → α → α → Int) : S4 L (fun a b c d => F b d c a) = S4 L F := (S4_swap12 L fun a b c d => F a d c b).trans (s4_0321 L F)
theorem s4_3201 (F : α → α → α → α → Int) : S4 L (fun a b c d => F d c a b) = S4 L F := (S4_swap23 L fun a b c d => F d b a c).trans (s4_3102 L F)
theorem s4_3120 (F : α → α → α → α → Int) : S4 L (fun a b c d => F d b c a) = S4 L F := (S4_swap12 L fun a b c d => F d a c b).trans (s4_3021 L F)
theorem s4_2310 (F : α → α → α → α → Int) : S4 L (fun a b c d => F c d b a) = S4 L F := (S4_swap12 L fun a b c d => F c d a b).trans (s4_2301 L F)
theorem s4_3210 (F : α → α → α → α → Int) : S4 L (fun a b c d => F d c b a) = S4 L F := (S4_swap12 L fun a b c d => F d c a b).trans (s4_3201 L F)
end
def e3 {α : Type} (a b c : α) : Nat → α
  | 0 => a
  | 1 => b
  | _ => c
def e4 {α : Type} (a b c d : α) : Nat → α
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d
theorem P3_cases {a b c : Nat} (h : P3 a b c) : (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 0 ∧ b = 2 ∧ c = 1) ∨ (a = 1 ∧ b = 0 ∧ c = 2) ∨ (a = 1 ∧ b = 2 ∧ c = 0) ∨ (a = 2 ∧ b = 0 ∧ c = 1) ∨ (a = 2 ∧ b = 1 ∧ c = 0) := by
  unfold P3 at h; omega
def perms4 : List (List Nat) := [[0, 1, 2, 3], [0, 1, 3, 2], [0, 2, 1, 3], [0, 2, 3, 1], [0, 3, 1, 2], [0, 3, 2, 1], [1, 0, 2, 3], [1, 0, 3, 2], [1, 2, 0, 3], [1, 2, 3, 0], [1, 3, 0, 2], [1, 3, 2, 0], [2, 0, 1, 3], [2, 0, 3, 1], [2, 1, 0, 3], [2, 1, 3, 0], [2, 3, 0, 1], [2, 3, 1, 0], [3, 0, 1, 2], [3, 0, 2, 1], [3, 1, 0, 2], [3, 1, 2, 0], [3, 2, 0, 1], [3, 2, 1, 0]]
theorem P4_all : (four.all fun a => four.all fun b => four.all fun c => four.all fun d => !decide (P4 a b c d) || perms4.contains [a, b, c, d]) = true := by decide +kernel
theorem P4_mem {a b c d : Nat} (h : P4 a b c d) : [a, b, c, d] ∈ perms4 := by
  have h0 := List.all_eq_true.1 P4_all a (mem_fourL h.1)
  have h1 := List.all_eq_true.1 h0 b (mem_fourL h.2.1)
  have h2 := List.all_eq_true.1 h1 c (mem_fourL h.2.2.1)
  have h3 := List.all_eq_true.1 h2 d (mem_fourL h.2.2.2.1)
  rw [decide_eq_true h, Bool.not_true, Bool.false_or] at h3
  exact List.contains_iff_mem.1 h3
theorem S3_re {α : Type} (L : List α) {s0 s1 s2 : Nat} (h : P3 s0 s1 s2) (F : α → α → α → Int) : S3 L (fun a b c => F (e3 a b c s0) (e3 a b c s1) (e3 a b c s2)) = S3 L F := by
  rcases P3_cases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact s3_012 L F
  · exact s3_021 L F
  · exact s3_102 L F
  · exact s3_120 L F
  · exact s3_201 L F
  · exact s3_210 L F
theorem S4_re {α : Type} (L : List α) {s0 s1 s2 s3 : Nat} (h : P4 s0 s1 s2 s3) (F : α → α → α → α → Int) :
    S4 L (fun a b c d => F (e4 a b c d s0) (e4 a b c d s1) (e4 a b c d s2) (e4 a b c d s3)) = S4 L F := by
  have h1 := P4_mem h
  simp only [perms4, List.mem_cons, List.cons.injEq, List.not_mem_nil, and_true, or_false] at h1
  rcases h1 with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · exact s4_0123 L F
  · exact s4_0132 L F
  · exact s4_0213 L F
  · exact s4_0231 L F
  · exact s4_0312 L F
  · exact s4_0321 L F
  · exact s4_1023 L F
  · exact s4_1032 L F
  · exact s4_1203 L F
  · exact s4_1230 L F
  · exact s4_1302 L F
  · exact s4_1320 L F
  · exact s4_2013 L F
  · exact s4_2031 L F
  · exact s4_2103 L F
  · exact s4_2130 L F
  · exact s4_2301 L F
  · exact s4_2310 L F
  · exact s4_3012 L F
  · exact s4_3021 L F
  · exact s4_3102 L F
  · exact s4_3120 L F
  · exact s4_3201 L F
  · exact s4_3210 L F
theorem S4_mono {α : Type} (L : List α) {F K : α → α → α → α → Int} (h : ∀ a b c d, F a b c d ≤ K a b c d) : S4 L F ≤ S4 L K := lsum_mono fun a _ => S3_mono L (h a)

/-! ## Configurations -/
/-- positions and pages of three named vertices of the first part and four named vertices of the second part -/
structure Cf where
  x : Nat → Nat
  y : Nat → Nat
  c : Nat → Nat → Nat
/-- other names for the vertices -/
def Cf.re (s t : Nat → Nat) (C : Cf) : Cf := ⟨fun a => C.x (s a), fun b => C.y (t b), fun a b => C.c (s a) (t b)⟩
/-- other names for the pages -/
def Cf.pg (r : Nat → Nat) (C : Cf) : Cf := ⟨C.x, C.y, fun a b => r (C.c a b)⟩
def Good (C : Cf) : Prop := (∀ a b, C.c a b < 3) ∧ ∀ a b, C.x a ≠ C.y b
/-- pairwise different vertices -/
def Dist (C : Cf) : Prop := Dst (fun a : Nat => C.x a) 0 1 2 ∧ Dst4 (fun b : Nat => C.y b) 0 1 2 3

section
variable {m n : Nat}
def pull (D : BookDrawing m n 3) (i : Nat → Fin m) (j : Nat → Fin n) : Cf := ⟨fun a => D.a (i a), fun b => D.b (j b), fun a b => (D.page (i a) (j b)).val⟩
theorem pull_good (D : BookDrawing m n 3) (i : Nat → Fin m) (j : Nat → Fin n) : Good (pull D i j) := ⟨fun a b => (D.page (i a) (j b)).isLt, fun a b => D.ab (i a) (j b)⟩

open Classical in
noncomputable def ind (p : Prop) : Int := if p then 1 else 0
theorem ind_true {p : Prop} (h : p) : ind p = 1 := by unfold ind; exact ite_eq_left h
theorem ind_false {p : Prop} (h : ¬ p) : ind p = 0 := by unfold ind; exact ite_eq_right h
theorem ind_bound (p : Prop) : 0 ≤ ind p ∧ ind p ≤ 1 := by
  by_cases h : p
  · rw [ind_true h]; omega
  · rw [ind_false h]; omega
theorem ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  by_cases hp : p
  · rw [ind_true hp, ind_true (h hp)]; omega
  · rw [ind_false hp]; exact (ind_bound q).1

/-- sum over all tuples of vertices -/
def SS (D : BookDrawing m n 3) (F : Cf → Int) : Int := S3 (List.finRange m) fun i0 i1 i2 => S4 (List.finRange n) fun j0 j1 j2 j3 => F (pull D (e3 i0 i1 i2) (e4 j0 j1 j2 j3))
/-- number of tuples with the property `P` -/
noncomputable def cnt (D : BookDrawing m n 3) (P : Cf → Prop) : Int := SS D fun C => ind (P C)
/-- number of all tuples -/
def tot (m n : Nat) : Int := (m : Int) * m * m * ((n : Int) * n * n * n)

section
variable (D : BookDrawing m n 3)
theorem SS_mono {F K : Cf → Int} (h : ∀ i j, F (pull D i j) ≤ K (pull D i j)) : SS D F ≤ SS D K := S3_mono _ fun _ _ _ => S4_mono _ fun _ _ _ _ => h _ _
theorem SS_ext {F K : Cf → Int} (h : ∀ i j, F (pull D i j) = K (pull D i j)) : SS D F = SS D K := S3_ext _ fun _ _ _ => S4_ext _ fun _ _ _ _ => h _ _
theorem SS_add (F K : Cf → Int) : SS D (fun C => F C + K C) = SS D F + SS D K := by simp only [SS, S4_add, S3_add]
theorem SS_smul (r : Int) (F : Cf → Int) : SS D (fun C => r * F C) = r * SS D F := by simp only [SS, S4_smul, S3_smul]
theorem SS_const (r : Int) : SS D (fun _ => r) = r * tot m n := by
  simp only [SS, S4_const, S3_const, List.length_finRange, tot]; grind
theorem cnt_mono {P Q : Cf → Prop} (h : ∀ i j, P (pull D i j) → Q (pull D i j)) : cnt D P ≤ cnt D Q := SS_mono D fun i j => ind_mono (h i j)
theorem cnt_or (P Q : Cf → Prop) : cnt D (fun C => P C ∨ Q C) ≤ cnt D P + cnt D Q := by
  unfold cnt
  rw [← SS_add]
  refine SS_mono D fun i j => ?_
  have h1 := ind_bound (P (pull D i j))
  have h2 := ind_bound (Q (pull D i j))
  by_cases h : P (pull D i j)
  · rw [ind_true h, ind_true (Or.inl h)]; omega
  · by_cases h' : Q (pull D i j)
    · rw [ind_true h', ind_true (Or.inr h')]; omega
    · rw [ind_false (fun k => k.elim h h')]; omega
theorem e3_re {α : Type} (a b c : α) (s0 s1 s2 : Nat) : (fun u => e3 a b c (e3 s0 s1 s2 u)) = e3 (e3 a b c s0) (e3 a b c s1) (e3 a b c s2) := by
  funext u
  match u with
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => rfl
theorem e4_re {α : Type} (a b c d : α) (s0 s1 s2 s3 : Nat) : (fun u => e4 a b c d (e4 s0 s1 s2 s3 u)) = e4 (e4 a b c d s0) (e4 a b c d s1) (e4 a b c d s2) (e4 a b c d s3) := by
  funext u
  match u with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | _ + 3 => rfl
/-- the sum does not depend on the names of the vertices -/
theorem SS_re (F : Cf → Int) {s0 s1 s2 t0 t1 t2 t3 : Nat} (hs : P3 s0 s1 s2) (ht : P4 t0 t1 t2 t3) : SS D (fun C => F (C.re (e3 s0 s1 s2) (e4 t0 t1 t2 t3))) = SS D F := by
  have h : ∀ i0 i1 i2 j0 j1 j2 j3, (pull D (e3 i0 i1 i2) (e4 j0 j1 j2 j3)).re (e3 s0 s1 s2) (e4 t0 t1 t2 t3) =
      pull D (e3 (e3 i0 i1 i2 s0) (e3 i0 i1 i2 s1) (e3 i0 i1 i2 s2)) (e4 (e4 j0 j1 j2 j3 t0) (e4 j0 j1 j2 j3 t1) (e4 j0 j1 j2 j3 t2) (e4 j0 j1 j2 j3 t3)) := by
    intro i0 i1 i2 j0 j1 j2 j3
    rw [← e3_re, ← e4_re]; rfl
  unfold SS
  simp only [h]
  rw [S3_re (List.finRange m) hs fun a b c => S4 (List.finRange n) fun j0 j1 j2 j3 => F (pull D (e3 a b c) (e4 (e4 j0 j1 j2 j3 t0) (e4 j0 j1 j2 j3 t1) (e4 j0 j1 j2 j3 t2) (e4 j0 j1 j2 j3 t3)))]
  exact S3_ext _ fun a b c => S4_re (List.finRange n) ht fun j0 j1 j2 j3 => F (pull D (e3 a b c) (e4 j0 j1 j2 j3))
end
end

/-! ## Rare properties -/
/-- the number of crossings of the construction -/
def U (m n : Nat) : Nat := (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6)
/-- it is at most `m² n² / 36` -/
theorem U_le (m n : Nat) : 36 * U m n ≤ m * m * (n * n) := by
  have h : ∀ m : Nat, 6 * ((m - 1) * (m - 2) / 6) ≤ m * m := fun m => Nat.le_trans (Nat.mul_div_le _ _) (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _))
  have h1 := Nat.mul_le_mul (h m) (h n)
  have e : 6 * ((m - 1) * (m - 2) / 6) * (6 * ((n - 1) * (n - 2) / 6)) = 36 * U m n := by unfold U; grind
  rw [e] at h1; exact h1
/-- `D` has at most `(1 + 1 / N) m² n² / 36` crossings -/
def Sparse (N : Nat) {m n : Nat} (D : BookDrawing m n 3) : Prop := 36 * N * crossings D ≤ (N + 1) * (m * m * (n * n))
theorem Sparse.mono {N N' m n : Nat} {D : BookDrawing m n 3} (h : Sparse N' D) (hN : N ≤ N') : Sparse N D := by
  unfold Sparse at *
  rcases Nat.eq_zero_or_pos N' with e | e
  · obtain rfl : N = 0 := by omega
    rw [Nat.mul_zero, Nat.zero_mul]; exact Nat.zero_le _
  refine Nat.le_of_mul_le_mul_left (c := N') ?_ e
  generalize m * m * (n * n) = T at *
  have h1 := Nat.mul_le_mul_left N h
  have h2 := Nat.mul_le_mul_right T (show N * (N' + 1) ≤ N' * (N + 1) by rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm N N']; omega)
  have e1 : N * (36 * N' * crossings D) = N' * (36 * N * crossings D) := by grind
  rw [e1, ← Nat.mul_assoc N] at h1
  rw [Nat.mul_assoc N'] at h2
  exact Nat.le_trans h1 h2
/-- in particular all drawings with at most as many crossings as the construction -/
theorem sparse_of_U (N : Nat) {m n : Nat} {D : BookDrawing m n 3} (h : crossings D ≤ U m n) : Sparse N D := by
  unfold Sparse
  have h1 := Nat.mul_le_mul_left N (Nat.le_trans (Nat.mul_le_mul_left 36 h) (U_le m n))
  have e : N * (36 * crossings D) = 36 * N * crossings D := by grind
  rw [e] at h1
  exact Nat.le_trans h1 (Nat.mul_le_mul_right _ (Nat.le_succ N))
/-- `P` holds for few drawings of `K_{3,4}` in every large drawing with at most `(1 + 1 / N) m² n² / 36` crossings -/
def Rare (P : Cf → Prop) : Prop := ∀ K : Nat, ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → ∀ D : BookDrawing m n 3, Sparse N D → (K : Int) * cnt D P ≤ tot m n
theorem tot_nonneg (m n : Nat) : 0 ≤ tot m n := by
  unfold tot
  have hm : (0 : Int) ≤ m := Int.natCast_nonneg _
  have hn : (0 : Int) ≤ n := Int.natCast_nonneg _
  exact Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hm hm) hm) (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hn hn) hn) hn)
theorem Rare.mono {P Q : Cf → Prop} (hQ : Rare Q) (h : ∀ C, Good C → P C → Q C) : Rare P := by
  intro K
  obtain ⟨N, hN⟩ := hQ K
  refine ⟨N, fun m n hm hn D hD => Int.le_trans (Int.mul_le_mul_of_nonneg_left ?_ (Int.natCast_nonneg K)) (hN m n hm hn D hD)⟩
  exact cnt_mono D fun i j => h _ (pull_good D i j)
theorem Rare.or {P Q : Cf → Prop} (hP : Rare P) (hQ : Rare Q) : Rare fun C => P C ∨ Q C := by
  intro K
  obtain ⟨N, hN⟩ := hP (2 * K)
  obtain ⟨N', hN'⟩ := hQ (2 * K)
  refine ⟨N + N', fun m n hm hn D hD => ?_⟩
  have h1 := hN m n (by omega) (by omega) D (hD.mono (Nat.le_add_right _ _))
  have h2 := hN' m n (by omega) (by omega) D (hD.mono (Nat.le_add_left _ _))
  have h3 := Int.mul_le_mul_of_nonneg_left (cnt_or D P Q) (Int.natCast_nonneg K)
  have e : ∀ z : Int, ((2 * K : Nat) : Int) * z = 2 * (K * z) := fun z => by rw [Int.natCast_mul, Int.mul_assoc]; rfl
  rw [e] at h1 h2
  rw [Int.mul_add] at h3
  omega
theorem Rare.false : Rare fun _ => False := by
  intro K
  refine ⟨0, fun m n _ _ D _ => ?_⟩
  have h : cnt D (fun _ => False) = 0 := by
    unfold cnt
    rw [SS_ext D (K := fun _ => 0) fun _ _ => ind_false id, SS_const, Int.zero_mul]
  rw [h, Int.mul_zero]; exact tot_nonneg m n
/-- finitely many rare properties -/
theorem Rare.list {α : Type} (P : α → Cf → Prop) : ∀ L : List α, (∀ p, p ∈ L → Rare (P p)) → Rare fun C => ∃ p, p ∈ L ∧ P p C
  | [], _ => Rare.false.mono fun C _ ⟨p, hp, _⟩ => by cases hp
  | q :: L, h => by
    refine ((h q (List.mem_cons_self)).or (Rare.list P L fun p hp => h p (List.mem_cons_of_mem _ hp))).mono ?_
    rintro C - ⟨p, hp, hC⟩
    rcases List.mem_cons.1 hp with rfl | hp
    · exact Or.inl hC
    · exact Or.inr ⟨p, hp, hC⟩
theorem Rare.re {P : Cf → Prop} (h : Rare P) {s0 s1 s2 t0 t1 t2 t3 : Nat} (hs : P3 s0 s1 s2) (ht : P4 t0 t1 t2 t3) : Rare fun C => P (C.re (e3 s0 s1 s2) (e4 t0 t1 t2 t3)) := by
  intro K
  obtain ⟨N, hN⟩ := h K
  refine ⟨N, fun m n hm hn D hD => ?_⟩
  have e : cnt D (fun C => P (C.re (e3 s0 s1 s2) (e4 t0 t1 t2 t3))) = cnt D P := SS_re D (fun C => ind (P C)) hs ht
  rw [e]; exact hN m n hm hn D hD

/-! ## Names of the pages -/
section
variable {m n : Nat}
/-- the drawing with other names for the pages -/
def paged (D : BookDrawing m n 3) (p q : Nat) : BookDrawing m n 3 where
  a := D.a
  b := D.b
  a_inj := D.a_inj
  b_inj := D.b_inj
  ab := D.ab
  page := fun i j => ⟨rn p q (D.page i j).val, rn_lt p q _⟩
theorem rn_inj {p q : Nat} (hp : p < 3) (hq : q < 3) (hpq : p ≠ q) {a b : Nat} (ha : a < 3) (hb : b < 3) : rn p q a = rn p q b ↔ a = b := by
  have h := beq_ren p hp q hq hpq a ha b hb
  constructor
  · intro e
    rw [e, Nat.beq_refl] at h
    exact Nat.eq_of_beq_eq_true h.symm
  · intro e; rw [e]
theorem crossings_paged (D : BookDrawing m n 3) {p q : Nat} (hp : p < 3) (hq : q < 3) (hpq : p ≠ q) : crossings (paged D p q) = crossings D := by
  have h : ∀ i j i' j', ((paged D p q).page i j = (paged D p q).page i' j') = (D.page i j = D.page i' j') := by
    intro i j i' j'
    apply propext
    rw [Fin.ext_iff, Fin.ext_iff]
    exact rn_inj hp hq hpq (D.page i j).isLt (D.page i' j').isLt
  unfold crossings
  simp only [h]
  rfl
end
theorem Rare.pg {P : Cf → Prop} (h : Rare P) {p q : Nat} (hp : p < 3) (hq : q < 3) (hpq : p ≠ q) : Rare fun C => P (C.pg (rn p q)) := by
  intro K
  obtain ⟨N, hN⟩ := h K
  refine ⟨N, fun m n hm hn D hD => ?_⟩
  have h1 := hN m n hm hn (paged D p q) (by unfold Sparse; rw [crossings_paged D hp hq hpq]; exact hD)
  exact h1
end BookCrossing.Stable
