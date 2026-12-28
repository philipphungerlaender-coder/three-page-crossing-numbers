import BookCrossing.Cyclic.Dense
/-!
Rows of the certificates in `Dense.lean`. A row belongs to one element of the set. It has 16 digits for every element, and the first 9 ones belong to the distances `0, …, 8`.
The sums over all gaps are computed for all distances at once: the values of the root in the reversed order are the digits of a small number, and this number is multiplied by the table.
-/
namespace BookCrossing.Cyclic
open BookCrossing BookCrossing.Check
open BookCrossing.Num (sumN sumN_congr sumN_comm sumN_mul)

theorem sumG_map {ι κ : Type} (F : κ → Nat) (g : ι → κ) : ∀ L : List ι, sumG F (L.map g) = sumG (fun a => F (g a)) L
  | [] => rfl
  | a :: L => by simp only [List.map_cons, sumG]; rw [sumG_map F g L]
theorem sumG_append {ι : Type} (F : ι → Nat) : ∀ L L' : List ι, sumG F (L ++ L') = sumG F L + sumG F L'
  | [], L' => by simp [sumG]
  | a :: L, L' => by simp only [List.cons_append, sumG]; rw [sumG_append F L L']; omega
theorem sumG_flatMap {ι κ : Type} (G : κ → List ι) (F : ι → Nat) : ∀ L : List κ, sumG F (L.flatMap G) = sumG (fun a => sumG F (G a)) L
  | [] => rfl
  | a :: L => by rw [List.flatMap_cons, sumG_append, sumG_flatMap G F L]; rfl
theorem sumG_range (F : Nat → Nat) : ∀ n, sumG F (List.range n) = sumN n F
  | 0 => rfl
  | n + 1 => by rw [List.range_succ, sumG_append, sumG_range F n]; simp [sumG, sumN]
theorem sumG_leC {ι : Type} {F : ι → Nat} {B : Nat} : ∀ {L : List ι}, (∀ a, a ∈ L → F a ≤ B) → sumG F L ≤ L.length * B
  | [], _ => Nat.zero_le _
  | a :: L, h => by
    simp only [sumG, List.length_cons, Nat.succ_mul]
    have := h a (by simp); have := sumG_leC (L := L) fun b hb => h b (by simp [hb]); omega
theorem sumG_congrM {ι : Type} {F G : ι → Nat} : ∀ {L : List ι}, (∀ a, a ∈ L → F a = G a) → sumG F L = sumG G L
  | [], _ => rfl
  | a :: L, h => by simp only [sumG]; rw [h a (by simp), sumG_congrM fun b hb => h b (by simp [hb])]
theorem sumG_addG {ι : Type} (F G : ι → Nat) : ∀ L : List ι, sumG (fun a => F a + G a) L = sumG F L + sumG G L
  | [] => rfl
  | a :: L => by simp only [sumG]; rw [sumG_addG F G L]; omega
theorem testBit_dgt (t A j c : Nat) (hc : c < t) : Nat.testBit A (t * j + c) = Nat.testBit (dgt t A j) c := by
  rw [dgt_eq, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, decide_eq_true hc, Bool.true_and, Nat.add_comm]

/-! ### Digits of shifted numbers -/
theorem dgt_shl (t X s J : Nat) : dgt t (X * 2 ^ (t * s)) J = if J < s then 0 else dgt t X (J - s) := by
  rw [dgt_eq]
  split
  · next h =>
    have e : X * 2 ^ (t * s) = 2 ^ (t * J) * (2 ^ t * (X * 2 ^ (t * (s - J - 1)))) := by
      have : 2 ^ (t * s) = 2 ^ (t * J) * (2 ^ t * 2 ^ (t * (s - J - 1))) := by
        rw [← Nat.pow_add, ← Nat.pow_add]; congr 1
        rw [show s = J + (1 + (s - J - 1)) by omega, Nat.mul_add, Nat.mul_add, Nat.mul_one]
        congr 3; omega
      rw [this]; grind
    rw [e, Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide)), Nat.mul_mod_right]
  · next h =>
    have e : 2 ^ (t * J) = 2 ^ (t * (J - s)) * 2 ^ (t * s) := by rw [← Nat.pow_add, ← Nat.mul_add]; congr 2; omega
    rw [e, Nat.mul_div_mul_right _ _ (Nat.pow_pos (by decide)), dgt_eq]
theorem dgt_shr (t X s J : Nat) : dgt t (X >>> (t * s)) J = dgt t X (J + s) := by
  rw [dgt_eq, dgt_eq, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add]
  congr 3; rw [Nat.mul_add]; omega
theorem dgt_two {t N X Y : Nat} (h : ∀ j, j < N → dgt t X j + dgt t Y j < 2 ^ t) {j : Nat} (hj : j < N) : dgt t (X + Y) j = dgt t X j + dgt t Y j := by
  have h1 := dgt_sum t N (fun p : Nat × Nat => p.1) (fun p => p.2) [(1, X), (1, Y)] (fun j hj => by simp only [sumG]; have := h j hj; omega) j hj
  simp only [sumG, Nat.one_mul, Nat.add_zero] at h1; exact h1
/-- only the first one of the 16 digits of an element is not 0 -/
def Z0 (t N X : Nat) : Prop := ∀ j, j < N → ∀ g, 0 < g → g < 16 → dgt t X (16 * j + g) = 0
theorem dgt_sh0 {t N X : Nat} (h : Z0 t N X) {y k d : Nat} (hy : y < N) (hk : k < 16) (hd : d < 9) : dgt t (X * 2 ^ (t * d)) (16 * y + k) = if k = d then dgt t X (16 * y) else 0 := by
  rw [dgt_shl]
  by_cases h1 : k = d
  · rw [ite_eq_left h1, ite_eq_right (by omega), show 16 * y + k - d = 16 * y by omega]
  · rw [ite_eq_right h1]
    split
    · rfl
    · by_cases h2 : d < k
      · rw [show 16 * y + k - d = 16 * y + (k - d) by omega]; exact h y hy _ (by omega) (by omega)
      · rw [show 16 * y + k - d = 16 * (y - 1) + (16 + k - d) by omega]; exact h (y - 1) (by omega) _ (by omega) (by omega)
/-- the first digit is copied to the digits `0, …, 8`, multiplied by the numbers `c` -/
noncomputable def bc (t : Nat) (c : Nat → Nat) (X : Nat) : Nat := Nat.mul (sumK 9 fun d => Nat.mul (c d) (Nat.pow 2 (Nat.mul t d))) X
theorem sumN_single (n k : Nat) (F : Nat → Nat) (hk : k < n) : sumN n (fun d => if k = d then F d else 0) = F k := by
  have key : ∀ n, sumN n (fun d => if k = d then F d else 0) = if k < n then F k else 0 := by
    intro n; induction n with
    | zero => rfl
    | succ n ih =>
      show sumN n _ + (if k = n then F n else 0) = _
      rw [ih]
      by_cases h1 : k = n
      · rw [h1, ite_eq_right (Nat.lt_irrefl n), ite_eq_left rfl, ite_eq_left (Nat.lt_succ_self n)]; omega
      · by_cases h2 : k < n
        · rw [ite_eq_left h2, ite_eq_right h1, ite_eq_left (by omega)]; omega
        · rw [ite_eq_right h2, ite_eq_right h1, ite_eq_right (by omega)]
  rw [key, ite_eq_left hk]
theorem dgt_bc {t N X A : Nat} (h : Z0 t N X) (c : Nat → Nat) (hc : ∀ d, d < 9 → ∀ y, y < N → c d * dgt t X (16 * y) ≤ A) (hA : 9 * A < 2 ^ t) {y k : Nat} (hy : y < N) (hk : k < 16) :
    dgt t (bc t c X) (16 * y + k) = if k < 9 then c k * dgt t X (16 * y) else 0 := by
  have e : bc t c X = sumG (fun d => c d * (X * 2 ^ (t * d))) (List.range 9) := by
    unfold bc
    rw [sumK_eq, sumG_range]
    show sumN 9 (fun d => c d * 2 ^ (t * d)) * X = _
    rw [Nat.mul_comm, ← sumN_mul]
    apply sumN_congr; intro d _; grind
  have b : ∀ J, J < 16 * N → sumG (fun d => c d * dgt t (X * 2 ^ (t * d)) J) (List.range 9) = if J % 16 < 9 then c (J % 16) * dgt t X (16 * (J / 16)) else 0 := by
    intro J hJ
    have e1 : J = 16 * (J / 16) + J % 16 := (Nat.div_add_mod J 16).symm
    have hy : J / 16 < N := by omega
    have hk : J % 16 < 16 := Nat.mod_lt _ (by decide)
    generalize J / 16 = y at *
    generalize J % 16 = k at *
    subst e1
    rw [sumG_range]
    have e2 : ∀ d, d < 9 → c d * dgt t (X * 2 ^ (t * d)) (16 * y + k) = if k = d then c d * dgt t X (16 * y) else 0 := fun d hd => by
      rw [dgt_sh0 h hy hk hd]; split <;> simp
    rw [sumN_congr e2]
    split
    · next h1 => exact sumN_single 9 k (fun d => c d * dgt t X (16 * y)) h1
    · next h1 =>
      have e3 : sumN 9 (fun d => if k = d then c d * dgt t X (16 * y) else 0) = sumN 9 fun _ => 0 := sumN_congr fun d hd => ite_eq_right (by omega)
      rw [e3]; rfl
  have hJ : 16 * y + k < 16 * N := by omega
  have h1 := dgt_sum t (16 * N) c (fun d => X * 2 ^ (t * d)) (List.range 9) (fun J hJ => by
    rw [b J hJ]
    split
    · next h1 => have := hc _ h1 (J / 16) (by omega); omega
    · exact Nat.lt_of_le_of_lt (Nat.zero_le _) hA) _ hJ
  rw [e, h1, b _ hJ, show (16 * y + k) % 16 = k by omega, show (16 * y + k) / 16 = y by omega]

/-! ### Lists of numbers -/
/-- `F L`, where the kernel evaluates the elements of `L` first -/
noncomputable def evL {α : Type} (L : List Nat) : (List Nat → α) → α := List.rec (motive := fun _ => (List Nat → α) → α) (fun F => F []) (fun a _ ih F => force a fun x => ih fun L => F (x :: L)) L
theorem evL_eq {α : Type} : ∀ (L : List Nat) (F : List Nat → α), evL L F = F L
  | [], _ => rfl
  | a :: L, F => by show force a (fun x => evL L fun L => F (x :: L)) = _; rw [force_eq, evL_eq L]
noncomputable def evLL {α : Type} (L : List (List Nat)) : (List (List Nat) → α) → α := List.rec (motive := fun _ => (List (List Nat) → α) → α) (fun F => F []) (fun a _ ih F => evL a fun x => ih fun L => F (x :: L)) L
theorem evLL_eq {α : Type} : ∀ (L : List (List Nat)) (F : List (List Nat) → α), evLL L F = F L
  | [], _ => rfl
  | a :: L, F => by show evL a (fun x => evLL L fun L => F (x :: L)) = _; rw [evL_eq, evLL_eq L]
theorem dotN_map {ι : Type} (f g : ι → Nat) : ∀ L : List ι, dotN (L.map f) (L.map g) = sumG (fun x => f x * g x) L
  | [] => rfl
  | a :: L => by show f a * g a + dotN (L.map f) (L.map g) = _; rw [dotN_map f g L]; rfl

namespace DC
variable (C : DC)
/-! ### Permutations of the blocks -/
/-- the last `T` bits of `X`, computed without a division -/
noncomputable def lowB (T X : Nat) : Nat := force X fun X => Nat.sub X (Nat.shiftLeft (Nat.shiftRight X T) T)
theorem lowB_eq (T X : Nat) : lowB T X = X % 2 ^ T := by
  unfold lowB; rw [force_eq]
  show X - (X >>> T) <<< T = _
  rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.mul_comm]
  have := Nat.div_add_mod X (2 ^ T)
  omega
/-- the blocks of `T` bits with the numbers of a list, one after the other -/
noncomputable def bpL (T X : Nat) (L : List Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun a _ ih => Nat.add (lowB T (Nat.shiftRight X (Nat.mul T a))) (Nat.shiftLeft ih T)) L
noncomputable def bp (b : Bool) (X : Nat) : Nat := force X fun X => force (Nat.mul C.t (Nat.mul 16 C.Q)) fun T => bpL T X (C.mb b)
variable {C}
theorem dgt_bpL (T X : Nat) : ∀ (L : List Nat) (k a : Nat), L[k]? = some a → dgt T (bpL T X L) k = dgt T X a
  | [], k, a, h => by simp at h
  | b :: L, k, a, h => by
    show dgt T (lowB T (X >>> (T * b)) + bpL T X L <<< T) k = _
    rw [lowB_eq]
    show dgt T (dgt T X b + bpL T X L <<< T) k = _
    have hb := dgt_lt T X b
    have hp : 0 < 2 ^ T := Nat.pow_pos (by decide)
    rw [Nat.shiftLeft_eq]
    match k, h with
    | 0, h =>
      have h' : b = a := by simpa using h
      rw [← h', dgt_eq T _ 0, Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
    | k + 1, h =>
      have ih := dgt_bpL T X L k a (by simpa using h)
      rw [← ih, dgt_eq T _ (k + 1), dgt_eq T _ k, show T * (k + 1) = T + T * k by rw [Nat.mul_succ]; omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, Nat.mul_comm, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hb, Nat.zero_add]
theorem dgt_bp (h : C.Facts) (b : Bool) (X : Nat) {j k : Nat} (hj : j < C.N) (hk : k < 16) : dgt C.t (C.bp b X) (16 * j + k) = dgt C.t X (16 * C.be b j + k) := by
  have hQ := h.q0
  have hq : j / C.Q < 6 := by rw [Nat.div_lt_iff_lt_mul hQ]; exact hj
  have hi : j % C.Q < C.Q := Nat.mod_lt _ hQ
  have hi' : 16 * (j % C.Q) + k < 16 * C.Q := by omega
  have e : ∀ a, 16 * (a * C.Q + j % C.Q) + k = a * (16 * C.Q) + (16 * (j % C.Q) + k) := fun a => by rw [Nat.mul_add, Nat.mul_left_comm]; omega
  have e1 : j = j / C.Q * C.Q + j % C.Q := by rw [Nat.mul_comm]; exact (Nat.div_add_mod j C.Q).symm
  have h2 : (C.mb b)[j / C.Q]? = some ((C.mb b).getD (j / C.Q) 0) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [h.blocks b]; exact hq)]; rfl
  have h3 : C.bp b X = bpL (C.t * (16 * C.Q)) X (C.mb b) := by unfold bp; rw [force_eq, force_eq]; rfl
  have h1 := dgt_add_mul C.t (C.bp b X) (j / C.Q) (16 * (j % C.Q) + k) (16 * C.Q) hi'
  rw [← e, ← e1] at h1
  rw [← h1, h3, dgt_bpL _ X _ _ _ h2, dgt_add_mul C.t X _ _ (16 * C.Q) hi', ← e]; rfl

/-! ### Products -/
variable (C)
/-- a digit of the sum of all products -/
def cv (a : Nat → Nat → Nat) (J : Nat) : Nat := sumG (fun x : Nat × Nat => a x.1 x.2 * dgt C.t (x.1 * 2 ^ (C.t * (7 - x.2))) J) C.idx
/-- numbers after the exchanges of a path -/
def pth (C : DC) : List Bool → Nat → List Nat
  | [], i => [i]
  | b :: p, i => i :: pth C p (C.be b i)
/-- sum over all permutations of the pages -/
noncomputable def nst (C : DC) (B : List Nat) : List Bool → List (List Nat) → Nat
  | [], As => dotN (As.headD []) B
  | b :: p, As => Nat.add (dotN (As.headD []) B) (C.bp b (nst C B p As.tail))
/-- the digits of this sum -/
def rk (C : DC) (a : Nat → Nat → Nat → Nat) : List Bool → Nat → Nat → Nat → Nat
  | [], i, j, k => C.cv (a i) (16 * j + k)
  | b :: p, i, j, k => C.cv (a i) (16 * j + k) + rk C a p (C.be b i) (C.be b j) k
/-- combines the digits that belong to the same distance -/
noncomputable def fo (X : Nat) : Nat := Nat.add (Nat.shiftRight X (Nat.mul C.t 7)) (Nat.shiftLeft X C.t)
/-- sum of `a` times the values at the distance `d` -/
def rg (C : DC) (a : Nat → Nat → Nat → Nat) (d : Nat) : List Bool → Nat → Nat → Nat
  | [], i, j => sumG (fun x : Nat × Nat => a i x.1 x.2 * C.val x.1 (x.2 + d) j) C.idx
  | b :: p, i, j => sumG (fun x : Nat × Nat => a i x.1 x.2 * C.val x.1 (x.2 + d) j) C.idx + rg C a d p (C.be b i) (C.be b j)
variable {C}
theorem digit_lt (h : C.Facts) {φ : Nat} (hφ : φ ∈ C.fam) {J : Nat} (hJ : J < 16 * C.N) : dgt C.t φ J < 2 ^ C.v := by
  have h1 := h.values φ hφ (J / 16) (by omega) (J % 16) (Nat.mod_lt _ (by decide))
  rw [Nat.div_add_mod J 16] at h1
  split at h1
  · exact h1
  · rw [h1]; exact Nat.pow_pos (by decide)
theorem cv_le (h : C.Facts) {a : Nat → Nat → Nat} {A : Nat} (ha : ∀ x, x ∈ C.idx → a x.1 x.2 ≤ A) {J : Nat} (hJ : J < 16 * C.N) : C.cv a J ≤ C.idx.length * (A * 2 ^ C.v) :=
  sumG_leC fun x hx => Nat.mul_le_mul (ha x hx) (by
    rw [dgt_shl]
    split
    · exact Nat.zero_le _
    · exact Nat.le_of_lt (digit_lt h (idx_mem hx).1 (by omega)))
theorem dgt_dot (h : C.Facts) {a : Nat → Nat → Nat} {A : Nat} (ha : ∀ x, x ∈ C.idx → a x.1 x.2 ≤ A) (hc : C.idx.length * (A * 2 ^ C.v) < 2 ^ C.t) {J : Nat} (hJ : J < 16 * C.N) :
    dgt C.t (dotN (C.fam.map fun φ => C.cA (a φ)) C.fam) J = C.cv a J := by
  have e : dotN (C.fam.map fun φ => C.cA (a φ)) C.fam = sumG (fun x : Nat × Nat => a x.1 x.2 * (x.1 * 2 ^ (C.t * (7 - x.2)))) C.idx := by
    have e1 := dotN_map (fun φ => C.cA (a φ)) (fun φ => φ) C.fam
    rw [List.map_id'] at e1
    rw [e1]
    unfold idx
    rw [sumG_flatMap]
    apply sumG_congrM; intro φ _
    rw [sumG_map, sumG_range]
    unfold cA; rw [sumK_eq, Nat.mul_comm, ← sumN_mul]
    apply sumN_congr; intro g _
    show φ * (a φ g * 2 ^ (C.t * (7 - g))) = _
    grind
  rw [e]
  exact dgt_sum C.t (16 * C.N) (fun x : Nat × Nat => a x.1 x.2) (fun x => x.1 * 2 ^ (C.t * (7 - x.2))) C.idx (fun J hJ => Nat.lt_of_le_of_lt (cv_le h ha hJ) hc) J hJ
theorem rk_le (h : C.Facts) {a : Nat → Nat → Nat → Nat} {A : Nat} (ha : ∀ i, i < C.N → ∀ x, x ∈ C.idx → a i x.1 x.2 ≤ A) :
    ∀ (p : List Bool) {i j k : Nat}, i < C.N → j < C.N → k < 16 → C.rk a p i j k ≤ (p.length + 1) * (C.idx.length * (A * 2 ^ C.v))
  | [], i, j, k, hi, hj, hk => by simpa [rk] using cv_le h (ha i hi) (J := 16 * j + k) (by omega)
  | b :: p, i, j, k, hi, hj, hk => by
    have h1 := cv_le h (ha i hi) (J := 16 * j + k) (by omega)
    have h2 := rk_le h ha p (h.act b i hi).1 (h.act b j hj).1 hk
    simp only [rk, List.length_cons]; rw [Nat.succ_mul (p.length + 1)]; omega
theorem dgt_nst (h : C.Facts) {a : Nat → Nat → Nat → Nat} {A : Nat} (ha : ∀ i, i < C.N → ∀ x, x ∈ C.idx → a i x.1 x.2 ≤ A) :
    ∀ (p : List Bool), (p.length + 1) * (C.idx.length * (A * 2 ^ C.v)) < 2 ^ C.t → ∀ {i j k : Nat}, i < C.N → j < C.N → k < 16 →
    dgt C.t (C.nst C.fam p ((C.pth p i).map fun i => C.fam.map fun φ => C.cA (a i φ))) (16 * j + k) = C.rk a p i j k
  | [], hc, i, j, k, hi, hj, hk => dgt_dot h (ha i hi) (by simpa using hc) (by omega)
  | b :: p, hc, i, j, k, hi, hj, hk => by
    have hc' : (p.length + 1) * (C.idx.length * (A * 2 ^ C.v)) < 2 ^ C.t := by
      simp only [List.length_cons] at hc; rw [Nat.succ_mul (p.length + 1)] at hc; omega
    have hc0 : C.idx.length * (A * 2 ^ C.v) < 2 ^ C.t := by rw [Nat.succ_mul] at hc'; omega
    have k2 : ∀ j, j < C.N → ∀ k, k < 16 → dgt C.t (C.bp b (C.nst C.fam p ((C.pth p (C.be b i)).map fun i => C.fam.map fun φ => C.cA (a i φ)))) (16 * j + k) = C.rk a p (C.be b i) (C.be b j) k := fun j hj k hk => by
      rw [dgt_bp h b _ hj hk, dgt_nst h ha p hc' (h.act b i hi).1 (h.act b j hj).1 hk]
    show dgt C.t (dotN (C.fam.map fun φ => C.cA (a i φ)) C.fam + C.bp b (C.nst C.fam p ((C.pth p (C.be b i)).map fun i => C.fam.map fun φ => C.cA (a i φ)))) (16 * j + k) = _
    rw [dgt_two (N := 16 * C.N) (fun J hJ => by
      have e : J = 16 * (J / 16) + J % 16 := (Nat.div_add_mod J 16).symm
      have h1 : J / 16 < C.N := by omega
      have h2 : J % 16 < 16 := Nat.mod_lt _ (by decide)
      rw [dgt_dot h (ha i hi) hc0 hJ]
      generalize J / 16 = j at *
      generalize J % 16 = k at *
      subst e
      rw [k2 j h1 k h2]
      exact Nat.lt_of_le_of_lt (rk_le h ha (b :: p) hi h1 h2) hc) (by omega), dgt_dot h (ha i hi) hc0 (by omega), k2 j hj k hk]; rfl
/-- the two digits that belong to the distance `d` -/
theorem fold_term (h : C.Facts) {x : Nat × Nat} (hx : x ∈ C.idx) {j d : Nat} (hj : j < C.N) (hd : d < 9) :
    dgt C.t (x.1 * 2 ^ (C.t * (7 - x.2))) (16 * j + (d + 7)) + (if d = 0 then 0 else dgt C.t (x.1 * 2 ^ (C.t * (7 - x.2))) (16 * j + (d - 1))) = C.val x.1 (x.2 + d) j := by
  obtain ⟨h1, h2⟩ := idx_mem hx
  have z : ∀ i, i < C.N → ∀ g, 8 ≤ g → g < 16 → dgt C.t x.1 (16 * i + g) = 0 := fun i hi g g1 g2 => by
    have := h.values x.1 h1 i hi g g2; rw [ite_eq_right (by omega)] at this; exact this
  unfold val
  rw [dgt_shl, dgt_shl, ite_eq_right (by omega), show 16 * j + (d + 7) - (7 - x.2) = 16 * j + (x.2 + d) by omega]
  by_cases c : x.2 + d < 8
  · rw [Nat.mod_eq_of_lt c]
    have e : (if d = 0 then 0 else if 16 * j + (d - 1) < 7 - x.2 then 0 else dgt C.t x.1 (16 * j + (d - 1) - (7 - x.2))) = 0 := by
      split
      · rfl
      · split
        · rfl
        · rw [show 16 * j + (d - 1) - (7 - x.2) = 16 * (j - 1) + (8 + (x.2 + d)) by omega]; exact z _ (by omega) _ (by omega) (by omega)
    rw [e]; rfl
  · rw [z j hj _ (by omega) (by omega), ite_eq_right (by omega), ite_eq_right (by omega), Nat.zero_add]
    congr 1; omega
theorem fold_row (h : C.Facts) (a : Nat → Nat → Nat → Nat) {d : Nat} (hd : d < 9) : ∀ (p : List Bool) {i j : Nat}, j < C.N → C.rk a p i j (d + 7) + (if d = 0 then 0 else C.rk a p i j (d - 1)) = C.rg a d p i j := by
  have key : ∀ {i j : Nat}, j < C.N → C.cv (a i) (16 * j + (d + 7)) + (if d = 0 then 0 else C.cv (a i) (16 * j + (d - 1))) = sumG (fun x : Nat × Nat => a i x.1 x.2 * C.val x.1 (x.2 + d) j) C.idx := by
    intro i j hj
    rw [← sumG_congrM fun x hx => congrArg (a i x.1 x.2 * ·) (fold_term h hx hj hd)]
    unfold cv
    by_cases c : d = 0
    · simp only [ite_eq_left c, Nat.add_zero]
    · simp only [ite_eq_right c, Nat.mul_add]; rw [sumG_addG]
  intro p
  induction p with
  | nil => intro i j hj; exact key hj
  | cons b p ih =>
    intro i j hj
    have h1 := key (i := i) hj
    have h2 := ih (i := C.be b i) (h.act b j hj).1
    simp only [rk, rg]
    split at h1 <;> split at h2 <;> rename_i c1 c2
    · rw [ite_eq_left c1]; omega
    · exact absurd c1 c2
    · exact absurd c2 c1
    · rw [ite_eq_right c1]; omega
/-- the last digit of every element is 0 -/
theorem rk_last (h : C.Facts) (a : Nat → Nat → Nat → Nat) : ∀ (p : List Bool) {i j : Nat}, j < C.N → C.rk a p i j 15 = 0 := by
  have key : ∀ {i j : Nat}, j < C.N → C.cv (a i) (16 * j + 15) = 0 := by
    intro i j hj
    unfold cv
    rw [sumG_congrM (G := fun _ => 0) fun x hx => ?_]
    · induction C.idx with
      | nil => rfl
      | cons _ L ih => simp only [sumG]; rw [ih]
    · obtain ⟨h1, h2⟩ := idx_mem hx
      have := h.values x.1 h1 j hj (8 + x.2) (by omega)
      rw [ite_eq_right (by omega)] at this
      rw [dgt_shl, ite_eq_right (by omega), show 16 * j + 15 - (7 - x.2) = 16 * j + (8 + x.2) by omega, this, Nat.mul_zero]
  intro p
  induction p with
  | nil => intro i j hj; exact key hj
  | cons b p ih => intro i j hj; simp only [rk]; rw [key hj, ih (h.act b j hj).1]
/-- the digits of the folded sum: a bound for all of them, and the values for the distances `0, …, 8` -/
theorem dgt_fo (h : C.Facts) {a : Nat → Nat → Nat → Nat} {A : Nat} (ha : ∀ i, i < C.N → ∀ x, x ∈ C.idx → a i x.1 x.2 ≤ A) (hc : 2 * (6 * (C.idx.length * (A * 2 ^ C.v))) < 2 ^ C.t) {i : Nat} (hi : i < C.N) :
    (∀ J, J < 16 * C.N - 7 → dgt C.t (C.fo (C.nst C.fam path ((C.pth path i).map fun i => C.fam.map fun φ => C.cA (a i φ)))) J ≤ 2 * (6 * (C.idx.length * (A * 2 ^ C.v)))) ∧
    (∀ j, j < C.N → ∀ d, d < 9 → dgt C.t (C.fo (C.nst C.fam path ((C.pth path i).map fun i => C.fam.map fun φ => C.cA (a i φ)))) (16 * j + d) = C.rg a d path i j) := by
  have hc' : (path.length + 1) * (C.idx.length * (A * 2 ^ C.v)) < 2 ^ C.t := by show 6 * _ < _; omega
  have nJ : ∀ J, J < 16 * C.N → dgt C.t (C.nst C.fam path ((C.pth path i).map fun i => C.fam.map fun φ => C.cA (a i φ))) J = C.rk a path i (J / 16) (J % 16) := fun J hJ => by
    have := dgt_nst h ha path hc' hi (j := J / 16) (k := J % 16) (by omega) (Nat.mod_lt _ (by decide))
    rw [Nat.div_add_mod J 16] at this; exact this
  have lJ : ∀ J, J < 16 * C.N → dgt C.t (C.nst C.fam path ((C.pth path i).map fun i => C.fam.map fun φ => C.cA (a i φ))) J ≤ 6 * (C.idx.length * (A * 2 ^ C.v)) := fun J hJ => by
    rw [nJ J hJ]; exact rk_le h ha path hi (by omega) (Nat.mod_lt _ (by decide))
  generalize C.nst C.fam path ((C.pth path i).map fun i => C.fam.map fun φ => C.cA (a i φ)) = X at *
  have e1 : ∀ J, dgt C.t (X >>> (C.t * 7)) J = dgt C.t X (J + 7) := fun J => dgt_shr C.t X 7 J
  have e2 : ∀ J, dgt C.t (X <<< C.t) J = if J < 1 then 0 else dgt C.t X (J - 1) := fun J => by
    rw [Nat.shiftLeft_eq]; have := dgt_shl C.t X 1 J; rw [Nat.mul_one] at this; exact this
  have b2 : ∀ J, J < 16 * C.N → dgt C.t (X <<< C.t) J ≤ 6 * (C.idx.length * (A * 2 ^ C.v)) := fun J hJ => by
    rw [e2]; split
    · exact Nat.zero_le _
    · exact lJ _ (by omega)
  have key : ∀ J, J < 16 * C.N - 7 → dgt C.t (C.fo X) J = dgt C.t X (J + 7) + (if J < 1 then 0 else dgt C.t X (J - 1)) := fun J hJ => by
    show dgt C.t (X >>> (C.t * 7) + X <<< C.t) J = _
    rw [dgt_two (N := 16 * C.N - 7) (fun J hJ => by have a1 := b2 J (by omega); have a2 := lJ (J + 7) (by omega); rw [e1]; omega) hJ, e1, e2]
  refine ⟨fun J hJ => ?_, fun j hj d hd => ?_⟩
  · have a1 := b2 J (by omega); have a2 := lJ (J + 7) (by omega)
    rw [e2] at a1; rw [key J hJ]; omega
  · rw [key _ (by omega), show 16 * j + d + 7 = 16 * j + (d + 7) by omega, nJ _ (by omega), show (16 * j + (d + 7)) / 16 = j by omega, show (16 * j + (d + 7)) % 16 = d + 7 by omega, ← fold_row h a hd path hj]
    congr 1
    by_cases c : d = 0
    · rw [ite_eq_left c]
      split
      · rfl
      · rw [nJ _ (by omega), show (16 * j + d - 1) % 16 = 15 by omega]; exact rk_last h a path (by omega)
    · rw [ite_eq_right c, ite_eq_right (by omega), nJ _ (by omega), show (16 * j + d - 1) / 16 = j by omega, show (16 * j + d - 1) % 16 = d - 1 by omega]

/-! ### The sums of products and the sums of values -/
theorem cA_congr {a b : Nat → Nat} (h : ∀ g, g < 8 → a g = b g) : C.cA a = C.cA b := by
  unfold cA; rw [sumK_eq, sumK_eq]; apply sumN_congr; intro g hg; rw [h g hg]
theorem pth_lt (h : C.Facts) : ∀ (p : List Bool) {i : Nat}, i < C.N → ∀ j, j ∈ C.pth p i → j < C.N
  | [], i, hi, j, hj => by rw [List.mem_singleton.mp hj]; exact hi
  | b :: p, i, hi, j, hj => by
    rcases List.mem_cons.mp hj with e | e
    · rw [e]; exact hi
    · exact pth_lt h p (h.act b i hi).1 j e
variable (C)
/-- the coefficients of an element, one number for every function; `R` contains the reversed tables -/
noncomputable def sc (R : List Nat) (i : Nat) : List Nat := R.map fun X => dgt (Nat.mul C.t 16) X i
/-- the sums of products for the element `o` -/
noncomputable def rowK (o : Nat) : Nat := C.fo (C.nst C.fam path ((C.pth path o).map (C.sc (C.fam.map C.rev))))
/-- the sums of all values -/
noncomputable def nsK : Nat := C.fo (C.nst C.fam path ((C.pth path 0).map fun _ => C.fam.map fun _ => C.cA fun _ => 1))
def rv (d i j : Nat) : Nat := sumG (fun x : Nat × Nat => C.val x.1 x.2 i * C.val x.1 (x.2 + d) j) C.idx
def r1 (d j : Nat) : Nat := sumG (fun x : Nat × Nat => C.val x.1 (x.2 + d) j) C.idx
def rz (C : DC) (d : Nat) : List Bool → Nat → Nat → Nat
  | [], i, j => C.rv d i j
  | b :: p, i, j => C.rv d i j + rz C d p (C.be b i) (C.be b j)
def ls (C : DC) : List Bool → Nat → Nat
  | [], j => C.r1 0 j
  | b :: p, j => C.r1 0 j + ls C p (C.be b j)
/-- the form for two elements -/
def P0 (d i j : Nat) : Int := lsum (fun w => C.e0 d (C.bew w i) (C.bew w j)) pws
/-- bounds for the digits -/
structure Cap : Prop where
  n1 : 2 * (6 * (C.idx.length * (2 ^ C.v * 2 ^ C.v))) < 2 ^ C.t
  n2 : 9 < 2 ^ C.t
  n3 : 2 * (6 * (C.idx.length * (1 * 2 ^ C.v))) < 2 ^ C.t
  n4 : 9 * 2 ^ C.w < 2 ^ C.t
  n5 : 64 < 2 ^ C.t
variable {C}
theorem rg_rz (d : Nat) : ∀ (p : List Bool) (i j : Nat), C.rg (fun i φ g => C.val φ g i) d p i j = C.rz d p i j
  | [], _, _ => rfl
  | b :: p, i, j => by simp only [rg, rz]; rw [rg_rz d p]; rfl
/-- the sum over all gaps does not depend on the distance -/
theorem r1_rot (d j : Nat) : C.r1 d j = C.r1 0 j := by
  have key : ∀ d, C.r1 d j = sumG (fun φ => sumN 8 fun g => C.val φ g j) C.fam := fun d => by
    unfold r1 idx
    rw [sumG_flatMap]
    apply sumG_congrM; intro φ _
    rw [sumG_map, sumG_range, ← sumN_rot (show d % 8 < 8 from Nat.mod_lt _ (by decide)) fun g => C.val φ g j]
    apply sumN_congr; intro g _
    show C.val φ (g + d) j = C.val φ ((d % 8 + g) % 8) j
    rw [val_mod, ← val_mod φ (g + d), ← val_mod φ (d % 8 + g)]; congr 1; omega
  rw [key, key]
theorem rg_ls (d : Nat) : ∀ (p : List Bool) (i j : Nat), C.rg (fun _ _ _ => 1) d p i j = C.ls p j := by
  have key : ∀ j, sumG (fun x : Nat × Nat => 1 * C.val x.1 (x.2 + d) j) C.idx = C.r1 0 j := fun j => by
    rw [← r1_rot d j]; exact sumG_congrM fun x _ => Nat.one_mul _
  intro p
  induction p with
  | nil => intro i j; exact key j
  | cons b p ih => intro i j; simp only [rg, ls]; rw [ih, key]
theorem r1_le (h : C.Facts) (d : Nat) {j : Nat} (hj : j < C.N) : C.r1 d j ≤ C.idx.length * 2 ^ C.v :=
  sumG_leC fun _ hx => Nat.le_of_lt (val_lt h hx _ hj)
theorem ls_le (h : C.Facts) : ∀ (p : List Bool) {j : Nat}, j < C.N → C.ls p j ≤ (p.length + 1) * (C.idx.length * 2 ^ C.v)
  | [], _, hj => by simpa [ls] using r1_le h 0 hj
  | b :: p, j, hj => by
    have h1 := r1_le h 0 hj
    have h2 := ls_le h p (h.act b j hj).1
    simp only [ls, List.length_cons]; rw [Nat.succ_mul (p.length + 1)]; omega
theorem dgt_and (t A B j : Nat) : dgt t (A &&& B) j = dgt t A j &&& dgt t B j := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [dgt_eq, Nat.testBit_and, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  cases decide (i < t) <;> simp
theorem revs (h : C.Facts) {φ : Nat} (hφ : φ ∈ C.fam) {j : Nat} (hj : j < C.N) : dgt (C.t * 16) (C.rev φ) j = C.cA fun g => dgt C.t φ (16 * j + g) := by
  have t0 : 0 < C.t := Nat.succ_pos _
  have hvt := h.vt
  have hT : C.v ≤ C.t * 16 := by omega
  have pv : 0 < 2 ^ C.v := Nat.pow_pos (by decide)
  have dm : ∀ j, j < C.N → dgt (C.t * 16) ((2 ^ C.v - 1) * oneN (C.t * 16) C.N) j = 2 ^ C.v - 1 := fun j hj => by
    have o1 : ∀ j, j < C.N → dgt (C.t * 16) (oneN (C.t * 16) C.N) j = 1 := fun j hj => by rw [oneN_eq (Nat.mul_pos t0 (by decide))]; exact onesN_dgt _ (Nat.mul_pos t0 (by decide)) _ _ hj
    have h1 := dgt_sum (C.t * 16) C.N (fun _ : Unit => 2 ^ C.v - 1) (fun _ => oneN (C.t * 16) C.N) [()] (fun j hj => by
      simp only [sumG]; rw [o1 j hj]
      have := Nat.pow_le_pow_right (show 0 < 2 by decide) hT; omega) j hj
    simp only [sumG] at h1
    rw [o1 j hj, Nat.mul_one, Nat.add_zero] at h1; exact h1
  have dz : ∀ g, g < 8 → dgt (C.t * 16) (φ >>> (C.t * g) &&& (2 ^ C.v - 1) * oneN (C.t * 16) C.N) j = dgt C.t φ (16 * j + g) := fun g hg => by
    have hv := h.values φ hφ j hj g (by omega)
    rw [ite_eq_left hg] at hv
    rw [dgt_and, dm j hj, Nat.and_two_pow_sub_one_eq_mod, ← Nat.mod_eq_of_lt hv, dgt_eq, dgt_eq, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hT), Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hvt)]
    congr 3; grind
  have e : C.rev φ = sumG (fun g => 2 ^ (C.t * (7 - g)) * (φ >>> (C.t * g) &&& (2 ^ C.v - 1) * oneN (C.t * 16) C.N)) (List.range 8) := by
    unfold rev; rw [force_eq, sumK_eq, sumG_range]
    apply sumN_congr; intro g _
    show (φ >>> (C.t * g) &&& _) <<< (C.t * (7 - g)) = _
    rw [Nat.shiftLeft_eq, Nat.mul_comm]; rfl
  have e2 : ∀ j, j < C.N → sumG (fun g => 2 ^ (C.t * (7 - g)) * dgt (C.t * 16) (φ >>> (C.t * g) &&& (2 ^ C.v - 1) * oneN (C.t * 16) C.N) j) (List.range 8) < 2 ^ (C.t * 16) := fun j hj => by
    refine Nat.lt_of_le_of_lt (sumG_leC (B := 2 ^ (C.t * 7) * 2 ^ C.v) fun g hg => ?_) ?_
    · refine Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.sub_le _ _))) ?_
      rw [dgt_and]
      refine Nat.le_trans Nat.and_le_right ?_
      rw [dm j hj]; omega
    · rw [List.length_range, ← Nat.pow_add, show 8 = 2 ^ 3 from rfl, ← Nat.pow_add]
      exact Nat.pow_lt_pow_right (by decide) (by omega)
  rw [e, dgt_sum (C.t * 16) C.N (fun g => 2 ^ (C.t * (7 - g))) (fun g => φ >>> (C.t * g) &&& (2 ^ C.v - 1) * oneN (C.t * 16) C.N) (List.range 8) e2 j hj, sumG_range]
  unfold cA; rw [sumK_eq]
  apply sumN_congr; intro g hg
  rw [dz g hg]; exact Nat.mul_comm _ _
theorem sc_eq (h : C.Facts) {i : Nat} (hi : i < C.N) : C.sc (C.fam.map C.rev) i = C.fam.map fun φ => C.cA fun g => C.val φ g i := by
  unfold sc
  rw [List.map_map]
  apply List.map_congr_left; intro φ hφ
  show dgt (C.t * 16) (C.rev φ) i = _
  rw [revs h hφ hi]
  exact cA_congr fun g hg => by unfold val; rw [Nat.mod_eq_of_lt hg]
theorem dgt_rowK (h : C.Facts) (hc : C.Cap) {o : Nat} (ho : o < C.N) :
    (∀ J, J < 16 * C.N - 7 → dgt C.t (C.rowK o) J ≤ 2 * (6 * (C.idx.length * (2 ^ C.v * 2 ^ C.v)))) ∧ (∀ j, j < C.N → ∀ d, d < 9 → dgt C.t (C.rowK o) (16 * j + d) = C.rz d path o j) := by
  have e : C.rowK o = C.fo (C.nst C.fam path ((C.pth path o).map fun i => C.fam.map fun φ => C.cA ((fun i φ g => C.val φ g i) i φ))) := by
    unfold rowK
    rw [List.map_congr_left fun i hi => sc_eq h (pth_lt h path ho i hi)]
  rw [e]
  have h1 := dgt_fo h (a := fun i φ g => C.val φ g i) (A := 2 ^ C.v) (fun i hi x hx => Nat.le_of_lt (val_lt h hx _ hi)) hc.n1 ho
  exact ⟨h1.1, fun j hj d hd => (h1.2 j hj d hd).trans (rg_rz d path o j)⟩
theorem dgt_nsK (h : C.Facts) (hc : C.Cap) (h0 : 0 < C.N) :
    (∀ J, J < 16 * C.N - 7 → dgt C.t C.nsK J ≤ 2 * (6 * (C.idx.length * (1 * 2 ^ C.v)))) ∧ (∀ j, j < C.N → ∀ d, d < 9 → dgt C.t C.nsK (16 * j + d) = C.ls path j) := by
  have h1 := dgt_fo h (a := fun _ _ _ => 1) (A := 1) (fun _ _ _ _ => Nat.le_refl _) hc.n3 h0
  exact ⟨h1.1, fun j hj d hd => (h1.2 j hj d hd).trans (rg_ls d path 0 j)⟩
/-- the form in terms of the sums of products and the sums of values -/
theorem P0_parts (d i j : Nat) : C.P0 d i j + C.off * ((C.ls path i : Int) + C.ls path j) = (C.rz d path i j : Int) + ((6 * (C.idx.length * (C.off * C.off)) : Nat) : Int) := by
  have key : ∀ i j, C.e0 d i j + C.off * ((C.r1 0 i : Int) + C.r1 0 j) = (C.rv d i j : Int) + ((C.idx.length * (C.off * C.off) : Nat) : Int) := by
    intro i j
    rw [← r1_rot d j]
    unfold e0 rv r1
    induction C.idx with
    | nil => simp [lsum, sumG]
    | cons x L ih =>
      simp only [lsum, sumG, List.length_cons, Nat.add_zero, Nat.succ_mul, Int.natCast_add, Int.natCast_mul] at ih ⊢
      generalize (C.val x.1 x.2 i : Int) = a at *
      generalize (C.val x.1 (x.2 + d) j : Int) = b at *
      generalize lsum _ L = s at *
      generalize (sumG _ L : Int) = s1 at *
      generalize (sumG _ L : Int) = s2 at *
      generalize (sumG _ L : Int) = s3 at *
      generalize (C.off : Int) = o at *
      grind
  have k0 := key i j
  have k1 := key (C.bew [true] i) (C.bew [true] j)
  have k2 := key (C.bew [true, false] i) (C.bew [true, false] j)
  have k3 := key (C.bew [true, false, true] i) (C.bew [true, false, true] j)
  have k4 := key (C.bew [true, false, true, false] i) (C.bew [true, false, true, false] j)
  have k5 := key (C.bew [true, false, true, false, true] i) (C.bew [true, false, true, false, true] j)
  unfold P0
  simp only [pws, path, lsum, rz, ls, Int.natCast_add, Int.mul_add]
  simp only [bew, Int.mul_add] at k0 k1 k2 k3 k4 k5 ⊢
  have e6 : ((6 * (C.idx.length * (C.off * C.off)) : Nat) : Int) = 6 * ((C.idx.length * (C.off * C.off) : Nat) : Int) := by simp only [Int.natCast_mul]; rfl
  rw [e6]
  omega

/-! ### Constant rows -/
variable (C)
/-- the numbers `q`, for all distances -/
noncomputable def q9 : Nat := bc C.t (fun _ => 1) C.q
/-- 1 for all elements and all distances -/
noncomputable def o9 : Nat := bc C.t (fun _ => 1) (oneN (Nat.mul C.t 16) C.N)
/-- 1 everywhere -/
noncomputable def one : Nat := oneN C.t (Nat.mul 16 C.N)
/-- the marks of all elements and all distances -/
noncomputable def top : Nat := Nat.mul (Nat.pow 2 C.c) C.o9
variable {C}
theorem t_pos : 0 < C.t := Nat.succ_pos _
theorem dgt_zero (t j : Nat) : dgt t 0 j = 0 := by rw [dgt_eq]; simp
theorem one_dgt {J : Nat} (hJ : J < 16 * C.N) : dgt C.t C.one J = 1 := by
  have e : C.one = onesN C.t (16 * C.N) := oneN_eq t_pos _
  rw [e]; exact onesN_dgt C.t t_pos (16 * C.N) J hJ
theorem dgt_one {t : Nat} (ht : 0 < t) (g : Nat) : dgt t 1 g = if g = 0 then 1 else 0 := by
  have h1 : 1 < 2 ^ t := Nat.one_lt_two_pow (by omega)
  rw [dgt_eq]
  by_cases c : g = 0
  · rw [ite_eq_left c, c, Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt h1]
  · have h2 : 1 < 2 ^ (t * g) := Nat.one_lt_two_pow (Nat.mul_ne_zero (by omega) c)
    rw [ite_eq_right c, Nat.div_eq_of_lt h2, Nat.zero_mod]
theorem ones16 {j g : Nat} (hj : j < C.N) (hg : g < 16) : dgt C.t (oneN (C.t * 16) C.N) (16 * j + g) = if g = 0 then 1 else 0 := by
  rw [oneN_eq (Nat.mul_pos t_pos (by decide)), Nat.mul_comm 16 j, ← dgt_add_mul C.t _ j g 16 hg, onesN_dgt _ (Nat.mul_pos t_pos (by decide)) _ _ hj]; exact dgt_one t_pos g
theorem ind0 (h : C.Facts) {i p : Nat} (hi : i < 8) (hp : p < 3) : Z0 C.t C.N (C.ind i p) := fun j hj => (h.marks i hi p hp j hj).2
theorem dgt_q9 (h : C.Facts) (hc : C.Cap) {j k : Nat} (hj : j < C.N) (hk : k < 16) : dgt C.t C.q9 (16 * j + k) = if k < 9 then dgt C.t C.q (16 * j) else 0 := by
  have := dgt_bc (t := C.t) (A := 2 ^ C.w) (fun j hj => (h.qs j hj).2) (fun _ => 1) (fun d _ y hy => by rw [Nat.one_mul]; exact Nat.le_of_lt (h.qs y hy).1) hc.n4 hj hk
  rw [Nat.one_mul] at this; exact this
theorem dgt_o9 (hc : C.Cap) {j k : Nat} (hj : j < C.N) (hk : k < 16) : dgt C.t C.o9 (16 * j + k) = if k < 9 then 1 else 0 := by
  have := dgt_bc (t := C.t) (X := oneN (C.t * 16) C.N) (N := C.N) (A := 1) (fun j hj g h1 h2 => by rw [ones16 hj h2]; exact ite_eq_right (by omega)) (fun _ => 1) (fun d _ y hy => by
    have := ones16 (C := C) hy (show 0 < 16 by decide)
    rw [Nat.add_zero, ite_eq_left rfl] at this; rw [this]; exact Nat.le_refl _) hc.n2 hj hk
  have e := ones16 (C := C) hj (show 0 < 16 by decide)
  rw [Nat.add_zero, ite_eq_left rfl] at e
  rw [e] at this; exact this

/-! ### Rows of the crossings -/
variable (C)
/-- crossings of the edge `i` on the page `q` with all elements, for all distances -/
noncomputable def rq (i q : Nat) : Nat := sumK 8 fun j => bc C.t (fun d => bif X 8 d i j then 1 else 0) (C.ind j q)
noncomputable def crL : List (List Nat) := (List.range 8).map fun i => (List.range 3).map fun q => C.rq i q
/-- crossings of the page function `e` with all elements -/
noncomputable def crN (e : Nat) (L : List (List Nat)) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun _ => 0) (fun a _ ih i => Nat.add (a.getD (uncode e i) 0) (ih (Nat.succ i))) L
variable {C}
theorem crN_eq (e : Nat) (f : Nat → Nat → Nat) : ∀ (n k : Nat), crN e ((List.range' k n).map fun i => (List.range 3).map fun q => f i q) k = sumG (fun i => f i (uncode e i)) (List.range' k n)
  | 0, _ => rfl
  | n + 1, k => by
    show ((List.range 3).map fun q => f k q).getD (uncode e k) 0 + crN e ((List.range' (k + 1) n).map fun i => (List.range 3).map fun q => f i q) (k + 1) = f k (uncode e k) + _
    rw [crN_eq e f n (k + 1)]
    congr 1
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (uncode_lt e k)]; rfl
theorem dgt_crN (h : C.Facts) (hc : C.Cap) (e : Nat) {j k : Nat} (hj : j < C.N) (hk : k < 16) : dgt C.t (crN e C.crL 0) (16 * j + k) = if k < 9 then crel 8 k (uncode e) (uncode (C.cdA j)) else 0 := by
  have h9 := hc.n2
  have b1 : ∀ i q, q < 3 → ∀ a, a < 8 → ∀ y, y < C.N → ∀ k, k < 16 → dgt C.t (bc C.t (fun d => bif X 8 d i a then 1 else 0) (C.ind a q)) (16 * y + k) = if k < 9 then (bif X 8 k i a then 1 else 0) * (if uncode (C.cdA y) a = q then 1 else 0) else 0 := fun i q hq a ha y hy k hk => by
    have h1 := dgt_bc (t := C.t) (A := 1) (ind0 h ha hq) (fun d => bif X 8 d i a then 1 else 0) (fun d _ y hy => by
      rw [(h.marks a ha q hq y hy).1]
      cases X 8 d i a <;> simp only [Bool.cond_true, Bool.cond_false] <;> split <;> omega) h9 hy hk
    rw [h1, (h.marks a ha q hq y hy).1]
  have e1 : crN e C.crL 0 = sumG (fun p : Nat × Nat => 1 * bc C.t (fun d => bif X 8 d p.1 p.2 then 1 else 0) (C.ind p.2 (uncode e p.1))) ((List.range 8).flatMap fun i => (List.range 8).map fun a => (i, a)) := by
    have := crN_eq e (fun i q => C.rq i q) 8 0
    rw [← List.range_eq_range'] at this
    unfold crL; rw [this, sumG_flatMap]
    apply sumG_congrM; intro i _
    rw [sumG_map, sumG_range]
    unfold rq; rw [sumK_eq]
    apply sumN_congr; intro a _; exact (Nat.one_mul _).symm
  have mem : ∀ p : Nat × Nat, p ∈ ((List.range 8).flatMap fun i => (List.range 8).map fun a => (i, a)) → p.2 < 8 := by decide
  have e2 : ∀ J, J < 16 * C.N → sumG (fun p : Nat × Nat => 1 * dgt C.t (bc C.t (fun d => bif X 8 d p.1 p.2 then 1 else 0) (C.ind p.2 (uncode e p.1))) J) ((List.range 8).flatMap fun i => (List.range 8).map fun a => (i, a))
      = if J % 16 < 9 then crel 8 (J % 16) (uncode e) (uncode (C.cdA (J / 16))) else 0 := fun J hJ => by
    have e3 : J = 16 * (J / 16) + J % 16 := (Nat.div_add_mod J 16).symm
    have h1 : J / 16 < C.N := by omega
    have h2 : J % 16 < 16 := Nat.mod_lt _ (by decide)
    rw [sumG_congrM (G := fun p : Nat × Nat => if J % 16 < 9 then (bif X 8 (J % 16) p.1 p.2 then 1 else 0) * (if uncode (C.cdA (J / 16)) p.2 = uncode e p.1 then 1 else 0) else 0) fun p hp => by
      have := b1 p.1 (uncode e p.1) (uncode_lt _ _) p.2 (mem p hp) (J / 16) h1 (J % 16) h2
      rw [← e3] at this; rw [this, Nat.one_mul]]
    split
    · rw [sumG_flatMap, sumG_range]
      unfold crel
      apply sumN_congr; intro i _
      rw [sumG_map, sumG_range]
      apply sumN_congr; intro a _
      show (bif X 8 (J % 16) i a then 1 else 0) * (if uncode (C.cdA (J / 16)) a = uncode e i then 1 else 0) = _
      by_cases c : uncode (C.cdA (J / 16)) a = uncode e i
      · rw [ite_eq_left c, c, Nat.mul_one, beq_self_eq_true, Bool.true_and]
      · have c' : (uncode e i == uncode (C.cdA (J / 16)) a) = false := by simpa using fun e => c e.symm
        rw [ite_eq_right c, c', Bool.false_and, Nat.mul_zero]; rfl
    · generalize ((List.range 8).flatMap fun i => (List.range 8).map fun a => (i, a)) = L
      induction L with
      | nil => rfl
      | cons _ L ih => simp only [sumG]; rw [ih]
  have hJ : 16 * j + k < 16 * C.N := by omega
  rw [e1, dgt_sum C.t (16 * C.N) (fun _ : Nat × Nat => 1) (fun p => bc C.t (fun d => bif X 8 d p.1 p.2 then 1 else 0) (C.ind p.2 (uncode e p.1))) _ (fun J hJ => by
    rw [e2 J hJ]
    split
    · exact Nat.lt_of_le_of_lt (crel_le 8 _ _ _) hc.n5
    · exact Nat.pow_pos (by decide)) _ hJ, e2 _ hJ, show (16 * j + k) % 16 = k by omega, show (16 * j + k) / 16 = j by omega]
end DC
end BookCrossing.Cyclic
