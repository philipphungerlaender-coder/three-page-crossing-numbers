import BookCrossing.Cyclic.StageAll
/-!
Certificates for a set of page functions that is closed under permutations of the pages. The elements of the set are numbered: there are `Q` representatives, and the six blocks of `Q` numbers belong to the six permutations.
A row of the certificate is a number with one digit for every element of the set. The form is `P(x, y) = ∑ U(h x) U(h y)`, summed over some functions `U`, all rotations and all permutations of the pages.
-/
namespace BookCrossing.Cyclic
open BookCrossing BookCrossing.Check
open BookCrossing.Num (sumN sumN_congr sumN_comm sumN_mul)

/-! ### Digits -/
theorem dgt_add_mul (t A k i Q : Nat) (hi : i < Q) : dgt t (dgt (t * Q) A k) i = dgt t A (k * Q + i) := by
  have h : dgt t (A / 2 ^ (t * Q * k) % 2 ^ (t * Q)) i = dgt t (A / 2 ^ (t * Q * k)) i := dgt_mod hi
  rw [dgt_eq (t * Q), h, dgt_eq, dgt_eq, Nat.div_div_eq_div_mul, ← Nat.pow_add]
  congr 3; rw [Nat.mul_add, Nat.mul_comm k Q, Nat.mul_assoc]
/-- digits of a difference -/
theorem dgt_sub {t N X G H : Nat} (e : X + G = H) (h : ∀ j, j < N → dgt t G j ≤ dgt t H j) (j : Nat) (hj : j < N) : dgt t X j + dgt t G j = dgt t H j := by
  have h1 : pkN t (fun j => dgt t H j - dgt t G j) N + pkN t (dgt t G) N = pkN t (dgt t H) N := by
    rw [← pkN_add]
    have key : ∀ n, n ≤ N → pkN t (fun j => dgt t H j - dgt t G j + dgt t G j) n = pkN t (dgt t H) n := by
      intro n; induction n with
      | zero => intro _; rfl
      | succ n ih => intro hn; simp only [pkN]; rw [ih (by omega), Nat.sub_add_cancel (h n (by omega))]
    exact key N (Nat.le_refl _)
  have h2 : (X + G) % 2 ^ (t * N) = pkN t (dgt t H) N := by rw [e, mod_pkN]
  have h3 : pkN t (fun j => dgt t H j - dgt t G j) N % 2 ^ (t * N) = X % 2 ^ (t * N) := by
    have l1 := pkN_lt (t := t) (F := fun j => dgt t H j - dgt t G j) N fun j _ => Nat.lt_of_le_of_lt (Nat.sub_le _ _) (dgt_lt t H j)
    have l2 := pkN_lt (t := t) (F := dgt t G) N fun j _ => dgt_lt t G j
    have l3 := pkN_lt (t := t) (F := dgt t H) N fun j _ => dgt_lt t H j
    rw [← h1, Nat.add_mod, mod_pkN t G N] at h2
    have l4 : X % 2 ^ (t * N) < 2 ^ (t * N) := Nat.mod_lt _ (Nat.pow_pos (by decide))
    rw [Nat.mod_eq_of_lt l1]
    generalize pkN t (fun j => dgt t H j - dgt t G j) N = a at *
    generalize pkN t (dgt t G) N = b at *
    generalize X % 2 ^ (t * N) = x at *
    generalize 2 ^ (t * N) = w at *
    rcases Nat.lt_or_ge (x + b) w with l5 | l5
    · rw [Nat.mod_eq_of_lt l5] at h2; omega
    · rw [Nat.mod_eq_sub_mod l5, Nat.mod_eq_of_lt (by omega)] at h2; omega
  have h4 : dgt t X j = dgt t H j - dgt t G j := by
    rw [← dgt_mod hj, ← h3, dgt_mod hj]
    exact dgt_pkN N (fun j _ => Nat.lt_of_le_of_lt (Nat.sub_le _ _) (dgt_lt t H j)) j hj
  have := h j hj; omega

/-- numbers with the same digit everywhere -/
noncomputable def onesN (t N : Nat) : Nat := Nat.rec (motive := fun _ => Nat) 0 (fun _ ih => Nat.add (Nat.shiftLeft ih t) 1) N
theorem onesN_dgt (t : Nat) (ht : 0 < t) : ∀ N j, j < N → dgt t (onesN t N) j = 1
  | 0, _, h => absurd h (by omega)
  | N + 1, j, h => by
    show dgt t (onesN t N <<< t + 1) j = 1
    have h1 : 1 < 2 ^ t := Nat.one_lt_two_pow (by omega)
    rw [Nat.shiftLeft_eq]
    match j, h with
    | 0, _ => rw [dgt_eq, Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h1]
    | j + 1, h =>
      have ih := onesN_dgt t ht N j (by omega)
      rw [dgt_eq] at ih ⊢
      rw [show t * (j + 1) = t + t * j by rw [Nat.mul_succ]; omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, Nat.mul_comm, Nat.mul_add_div (Nat.pow_pos (by decide)), Nat.div_eq_of_lt h1, Nat.add_zero]; exact ih

/-- the same number, computed by a division -/
noncomputable def oneN (t N : Nat) : Nat := Nat.div (Nat.sub (Nat.pow 2 (Nat.mul t N)) 1) (Nat.sub (Nat.pow 2 t) 1)
theorem oneN_eq {t : Nat} (ht : 0 < t) (N : Nat) : oneN t N = onesN t N := by
  have h1 : 2 ≤ 2 ^ t := by have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 1 ≤ t from ht); omega
  have key : ∀ N, onesN t N * (2 ^ t - 1) + 1 = 2 ^ (t * N) := by
    intro N
    induction N with
    | zero => show 0 * _ + 1 = 2 ^ (t * 0); simp
    | succ N ih =>
      show (onesN t N <<< t + 1) * (2 ^ t - 1) + 1 = _
      rw [Nat.shiftLeft_eq, show t * (N + 1) = t * N + t from Nat.mul_succ _ _, Nat.pow_add, ← ih]
      obtain ⟨w, hw⟩ : ∃ w, 2 ^ t = w + 1 := ⟨2 ^ t - 1, by omega⟩
      rw [hw, Nat.add_sub_cancel]; grind
  show (2 ^ (t * N) - 1) / (2 ^ t - 1) = _
  rw [← key N, Nat.add_sub_cancel]
  exact Nat.mul_div_cancel _ (by omega)

/-! ### Certificates -/
/-- `Q` representatives, digits of `c + 1` bits, values of `v` bits, common factor `M` of the crossings, weight `mu` of the cluster term, a table for every function, bounds `u * q` for the diagonal with numbers `q` of `w` bits,
marks for the pages of the elements, the page functions of the elements, the numbers of the page functions, and the permutations of the six blocks.
Every table has 16 digits for every element: the first 8 ones belong to the 8 gaps, and the others are 0. The numbers `q` and the marks are in the first digit. -/
structure DC where
  c : Nat
  v : Nat
  w : Nat
  Q : Nat
  M : Nat
  mu : Nat
  u : Nat
  fam : List Nat
  q : Nat
  ind : Nat → Nat → Nat
  cds : Nat
  inv : Nat
  mA : List Nat
  mB : List Nat
  opt : List Opt

namespace DC
variable (C : DC)
def t : Nat := Nat.succ C.c
def N : Nat := Nat.mul 6 C.Q
def off : Nat := Nat.pow 2 (Nat.sub C.v 1)
/-- number of a page function -/
def ix (e : Nat) : Nat := dgt 11 C.inv e
/-- page function with a given number -/
def cdA (j : Nat) : Nat := dgt 13 C.cds j
/-- the page function belongs to the set -/
def In (e : Nat) : Prop := C.ix e < C.N ∧ C.cdA (C.ix e) = e
def mb (b : Bool) : List Nat := bif b then C.mA else C.mB
/-- the number after an exchange of pages -/
def be (b : Bool) (j : Nat) : Nat := Nat.add (Nat.mul ((C.mb b).getD (Nat.div j C.Q) 0) C.Q) (Nat.mod j C.Q)
def bew (C : DC) : List Bool → Nat → Nat
  | [], j => j
  | b :: w, j => bew C w (C.be b j)
/-- all pairs of a function and a gap -/
def idx : List (Nat × Nat) := C.fam.flatMap fun φ => (List.range 8).map fun g => (φ, g)
/-- value of a function -/
def val (φ g j : Nat) : Nat := dgt C.t φ (16 * j + g % 8)

/-- the numbers `a 0, …, a 7` as digits in the reversed order -/
noncomputable def cA (a : Nat → Nat) : Nat := sumK 8 fun g => Nat.mul (a g) (Nat.pow 2 (Nat.mul C.t (Nat.sub 7 g)))

/-- the 8 digits of every element in the reversed order -/
noncomputable def rev (X : Nat) : Nat :=
  force (Nat.mul (Nat.sub (Nat.pow 2 C.v) 1) (oneN (Nat.mul C.t 16) C.N)) fun m => sumK 8 fun g => Nat.shiftLeft (Nat.land (Nat.shiftRight X (Nat.mul C.t g)) m) (Nat.mul C.t (Nat.sub 7 g))

/-- small facts about the data -/
structure Facts : Prop where
  q0 : 0 < C.Q
  v0 : 0 < C.v
  vt : C.v ≤ C.t
  values : ∀ φ, φ ∈ C.fam → ∀ j, j < C.N → ∀ g, g < 16 → if g < 8 then dgt C.t φ (16 * j + g) < 2 ^ C.v else dgt C.t φ (16 * j + g) = 0
  qs : ∀ j, j < C.N → dgt C.t C.q (16 * j) < 2 ^ C.w ∧ ∀ g, 0 < g → g < 16 → dgt C.t C.q (16 * j + g) = 0
  marks : ∀ i, i < 8 → ∀ p, p < 3 → ∀ j, j < C.N → dgt C.t (C.ind i p) (16 * j) = (if uncode (C.cdA j) i = p then 1 else 0) ∧ ∀ g, 0 < g → g < 16 → dgt C.t (C.ind i p) (16 * j + g) = 0
  inv : ∀ j, j < C.N → C.ix (C.cdA j) = j
  act : ∀ b : Bool, ∀ j, j < C.N → C.be b j < C.N ∧ C.cdA (C.be b j) = (code 8 fun i => act [b] (uncode (C.cdA j) i)) ∧ dgt C.t C.q (16 * C.be b j) = dgt C.t C.q (16 * j)
  blocks : ∀ b : Bool, (C.mb b).length = 6
  opt : ∀ e, e ∈ C.opt → e.g < 8 ∧ e.k < 6
  part : ∀ e, e ∈ C.opt → e.p < 3

variable {C}
theorem ix_step (h : C.Facts) (b : Bool) (x : Ty 8) (hx : C.In (code 8 (rel x))) : C.In (code 8 (rel (pm [b] x))) ∧ C.ix (code 8 (rel (pm [b] x))) = C.be b (C.ix (code 8 (rel x))) := by
  obtain ⟨h1, h2⟩ := hx
  obtain ⟨h3, h4, _⟩ := h.act b _ h1
  have e : code 8 (rel (pm [b] x)) = C.cdA (C.be b (C.ix (code 8 (rel x)))) := by
    rw [h4, h2, rel_pm]; exact code_congr fun i hi => by rw [uncode_code (rel_lt x) i hi]
  have e1 : C.ix (code 8 (rel (pm [b] x))) = C.be b (C.ix (code 8 (rel x))) := by rw [e]; exact h.inv _ h3
  exact ⟨⟨by rw [e1]; exact h3, by rw [e1]; exact e.symm⟩, e1⟩
theorem ix_pm (h : C.Facts) : ∀ (w : List Bool) (x : Ty 8), C.In (code 8 (rel x)) → C.In (code 8 (rel (pm w x))) ∧ C.ix (code 8 (rel (pm w x))) = C.bew w (C.ix (code 8 (rel x)))
  | [], _, hx => ⟨hx, rfl⟩
  | b :: w, x, hx => by
    obtain ⟨h1, h2⟩ := ix_step h b x hx
    obtain ⟨h3, h4⟩ := ix_pm h w (pm [b] x) h1
    rw [pm_cons]
    exact ⟨h3, by rw [h4, h2]; rfl⟩
theorem idx_mem {x : Nat × Nat} (h : x ∈ C.idx) : x.1 ∈ C.fam ∧ x.2 < 8 := by
  obtain ⟨φ, h1, h2⟩ := List.mem_flatMap.mp h
  obtain ⟨g, h3, rfl⟩ := List.mem_map.mp h2
  exact ⟨h1, List.mem_range.mp h3⟩
theorem val_lt (h : C.Facts) {x : Nat × Nat} (hx : x ∈ C.idx) (g : Nat) {j : Nat} (hj : j < C.N) : C.val x.1 g j < 2 ^ C.v := by
  have hg : g % 8 < 8 := Nat.mod_lt _ (by decide)
  have h1 := h.values x.1 (idx_mem hx).1 j hj (g % 8) (by omega)
  rw [ite_eq_left hg] at h1; exact h1

/-! ### The form on types -/
variable (C)
/-- one term of the form, for two gaps and two numbers -/
def eg (g h i j : Nat) : Int := lsum (fun x : Nat × Nat => ((C.val x.1 (x.2 + g) i : Int) - C.off) * ((C.val x.1 (x.2 + h) j : Int) - C.off)) C.idx
def e0 (d i j : Nat) : Int := lsum (fun x : Nat × Nat => ((C.val x.1 x.2 i : Int) - C.off) * ((C.val x.1 (x.2 + d) j : Int) - C.off)) C.idx
/-- number of a type after a permutation of the pages -/
def nu (w : List Bool) (x : Ty 8) : Nat := C.ix (code 8 (rel (pm w x)))
/-- the exchanges lead through all six permutations of the pages -/
def path : List Bool := [true, false, true, false, true]
def pws : List (List Bool) := [[], [true], [true, false], [true, false, true], [true, false, true, false], [true, false, true, false, true]]
def P (x y : Ty 8) : Int := lsum (fun w => C.eg x.g y.g (C.nu w x) (C.nu w y)) pws
variable {C}
theorem val_mod (φ g j : Nat) : C.val φ (g % 8) j = C.val φ g j := by unfold val; rw [Nat.mod_mod]
theorem lsum_idx (F : Nat × Nat → Int) : lsum F C.idx = lsum (fun φ => isum 8 fun t => F (φ, t)) C.fam := by
  unfold idx; rw [lsum_flatMap]
  apply lsum_ext; intro φ; rw [lsum_map, lsum_range]
theorem eg_eq {g h : Nat} (hg : g < 8) (i j : Nat) : C.eg g h i j = C.e0 (if g ≤ h then h - g else h + 8 - g) i j := by
  unfold eg e0
  rw [lsum_idx, lsum_idx]
  apply lsum_ext; intro φ
  have h1 := isum_rot hg fun u => ((C.val φ u i : Int) - C.off) * ((C.val φ (u + (if g ≤ h then h - g else h + 8 - g)) j : Int) - C.off)
  rw [← h1]
  apply isum_congr; intro t _
  show ((C.val φ (t + g) i : Int) - C.off) * ((C.val φ (t + h) j : Int) - C.off) = _
  rw [val_mod, ← val_mod φ (t + h), rot_index (h := h) hg, val_mod]
theorem P_eq (x y : Ty 8) : C.P x y = lsum (fun w => C.e0 (dist x y) (C.nu w x) (C.nu w y)) pws := by
  unfold P; apply lsum_ext; intro w; exact eg_eq x.g.isLt _ _
theorem e0_mod (d i j : Nat) : C.e0 (d % 8) i j = C.e0 d i j := by
  unfold e0; apply lsum_ext; intro x
  rw [← val_mod x.1 (x.2 + d % 8), Nat.add_mod_mod, val_mod]
theorem P_symm (x y : Ty 8) : C.P x y = C.P y x := by
  unfold P eg; apply lsum_ext; intro w; apply lsum_ext; intro x; exact Int.mul_comm _ _
theorem dsum_P (T : List (Ty 8)) : 0 ≤ dsum C.P T := by
  refine CC.dsum_lsum (fun w (x y : Ty 8) => C.eg x.g y.g (C.nu w x) (C.nu w y)) T pws fun w _ => ?_
  refine CC.dsum_lsum (fun (a : Nat × Nat) (x y : Ty 8) => ((C.val a.1 (a.2 + x.g) (C.nu w x) : Int) - C.off) * ((C.val a.1 (a.2 + y.g) (C.nu w y) : Int) - C.off)) T C.idx fun a _ => ?_
  have h := dsum_sq 1 (fun x : Ty 8 => (C.val a.1 (a.2 + x.g) (C.nu w x) : Int) - C.off) T
  simpa using h
theorem pm_eq {w w' : List Bool} (h : ∀ z, z < 3 → act w z = act w' z) (x : Ty 8) : pm w x = pm w' x := by
  unfold pm; congr 1; funext i; exact Fin.ext (h _ (x.f i).isLt)
/-- the words of all permutations after an exchange of pages -/
def wst (b : Bool) : List (List Bool) := bif b then [[true], [], [true, false, true, false, true], [true, false, true, false], [true, false, true], [true, false]] else [[true, false, true, false, true], [true, false, true, false], [true, false, true], [true, false], [true], []]
theorem wst_perm : ∀ b : Bool, (wst b).Perm pws := by decide
theorem P_step (b : Bool) (x y : Ty 8) : C.P (pm [b] x) (pm [b] y) = C.P x y := by
  unfold P
  have e : ∀ F : List Bool → Int, lsum F pws = lsum F (wst b) := fun F => (lsum_perm F (wst_perm b)).symm
  rw [e fun w => C.eg x.g y.g (C.nu w x) (C.nu w y)]
  have h : ∀ (w w' : List Bool), (∀ z, z < 3 → act w (act [b] z) = act w' z) → C.eg x.g y.g (C.nu w (pm [b] x)) (C.nu w (pm [b] y)) = C.eg x.g y.g (C.nu w' x) (C.nu w' y) := fun w w' hw => by
    have k : ∀ x : Ty 8, pm w (pm [b] x) = pm w' x := fun x => by
      rw [← pm_cons]; exact pm_eq (fun z hz => by have := hw z hz; cases b <;> exact this) x
    unfold nu; rw [k x, k y]
  show lsum (fun w => C.eg x.g y.g (C.nu w (pm [b] x)) (C.nu w (pm [b] y))) pws = _
  cases b with
  | true =>
    simp only [pws, wst, Bool.cond_true, lsum]
    rw [h [] [true] (by decide), h [true] [] (by decide), h [true, false] [true, false, true, false, true] (by decide), h [true, false, true] [true, false, true, false] (by decide), h [true, false, true, false] [true, false, true] (by decide), h [true, false, true, false, true] [true, false] (by decide)]
  | false =>
    simp only [pws, wst, Bool.cond_false, lsum]
    rw [h [] [true, false, true, false, true] (by decide), h [true] [true, false, true, false] (by decide), h [true, false] [true, false, true] (by decide), h [true, false, true] [true, false] (by decide), h [true, false, true, false] [true] (by decide), h [true, false, true, false, true] [] (by decide)]
theorem P_pm : ∀ (w : List Bool) (x y : Ty 8), C.P (pm w x) (pm w y) = C.P x y
  | [], _, _ => rfl
  | b :: w, x, y => by rw [pm_cons b w x, pm_cons b w y, P_pm w, P_step]
end DC
end BookCrossing.Cyclic
