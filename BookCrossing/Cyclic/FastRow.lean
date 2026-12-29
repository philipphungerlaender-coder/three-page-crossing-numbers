import BookCrossing.Cyclic.StageAll
import BookCrossing.Cyclic.DenseRow
/-!
A faster evaluation of the rows of a certificate for all types (`FC`). The tables for all permutations of the pages and the rows of the crossings are computed once for many rows.
For the distance `d`, not the tables are rotated but the values of the root, which are small numbers.
-/
namespace BookCrossing.Cyclic
open BookCrossing BookCrossing.Check
open BookCrossing.Num (W W_pos upd pack pack_lt pack_add pack_smul pack_const pack_congr pack_sumN ones ones_lt join join_eq Local sumN sumN_congr sumN_comm sumN_mul sumN_zero)

/-! ### Lists of numbers -/
theorem dotN_get : ∀ X Y : List Nat, X.length ≤ Y.length → dotN X Y = sumN X.length fun i => X.getD i 0 * Y.getD i 0
  | [], _, _ => rfl
  | x :: X, [], h => absurd h (by simp)
  | x :: X, y :: Y, h => by
    show x * y + dotN X Y = _
    rw [dotN_get X Y (by simpa using h), List.length_cons, sumN_shift]; rfl
theorem getD_map {ι : Type} (f : ι → Nat) (L : List ι) {i : Nat} {a : ι} (h : L[i]? = some a) : (L.map f).getD i 0 = f a := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, h]; rfl
/-- a sum of products, where the second factor is rotated: the list of its values is given twice, and the first values are dropped -/
theorem dotN_drop {m d : Nat} (hd : d ≤ m) (F G : Nat → Nat) :
    dotN ((List.range m).map G) (((List.range m).map F ++ (List.range m).map F).drop (m - d)) = sumN m fun t => F t * G ((t + d) % m) := by
  rw [dotN_get _ _ (by simp; omega), List.length_map, List.length_range]
  have e1 : ∀ i, i < m → ((List.range m).map G).getD i 0 * (((List.range m).map F ++ (List.range m).map F).drop (m - d)).getD i 0 = G i * F ((i + (m - d)) % m) := fun i hi => by
    have a1 : ((List.range m).map G).getD i 0 = G i := getD_map G _ (List.getElem?_range hi)
    rw [a1]; congr 1
    rw [List.getD_eq_getElem?_getD, List.getElem?_drop]
    rcases Nat.lt_or_ge (m - d + i) m with h | h
    · rw [List.getElem?_append_left (by simpa using h), List.getElem?_map, List.getElem?_range h, Nat.mod_eq_of_lt (by omega), Nat.add_comm]; rfl
    · rw [List.getElem?_append_right (by simpa using h), List.length_map, List.length_range, List.getElem?_map, List.getElem?_range (by omega)]
      show F _ = F _
      rw [Nat.add_comm i, Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
  rw [sumN_congr e1]
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; rfl
  have h1 := sumN_rot (m := m) (g := d % m) (Nat.mod_lt _ hm) fun i => G i * F ((i + (m - d)) % m)
  rw [← h1]
  apply sumN_congr; intro t ht
  have e2 : (d % m + t) % m = (t + d) % m := by rw [Nat.mod_add_mod, Nat.add_comm]
  have e3 : ((t + d) % m + (m - d)) % m = t := by rw [Nat.mod_add_mod, show t + d + (m - d) = t + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ht]
  show G ((d % m + t) % m) * F (((d % m + t) % m + (m - d)) % m) = _
  rw [e2, e3, Nat.mul_comm]
/-- products of two lists of lists -/
noncomputable def dotB (e : Nat) (K : List (List Nat)) : List (List Nat) → Nat :=
  List.rec (motive := fun _ => List (List Nat) → Nat) (fun _ => 0) (fun B _ ih As => List.rec (motive := fun _ => Nat) 0 (fun A As' _ => Nat.add (dotN B (A.drop e)) (ih As')) As) K
theorem dotB_map {ι : Type} (e : Nat) (f g : ι → List Nat) : ∀ L : List ι, dotB e (L.map f) (L.map g) = sumG (fun x => dotN (f x) ((g x).drop e)) L
  | [] => rfl
  | a :: L => by show dotN (f a) ((g a).drop e) + dotB e (L.map f) (L.map g) = _; rw [dotB_map e f g L]; rfl

namespace FC
variable (C : FC)
/-! ### Products -/
/-- the tables of a family for all rotations -/
noncomputable def bt (φ : Nat → Nat) : List Nat := (List.range C.m).map fun t => C.tb φ t
/-- the values of the page function `c` in these tables, given twice -/
noncomputable def ba (c : Nat) (B : List Nat) : List Nat := (B.map fun T => C.ext C.b T c) ++ B.map fun T => C.ext C.b T c
/-- rows of the crossings of an edge -/
noncomputable def cl (d : Nat) : List (List Nat) := (List.range C.m).map fun i => (List.range 3).map fun q => sumK C.m fun j => bif X C.m d i j then msk C.b j q C.M C.m else 0
/-- the page function `c` after the exchanges of pages in a list -/
noncomputable def pth (qs : List Nat) : Nat → List Nat := List.rec (motive := fun _ => Nat → List Nat) (fun c => [c]) (fun q _ ih c => c :: ih (C.trc q c)) qs
/-- the sum of the products for all permutations of the pages: every partial sum is computed with the same tables, and then its digits are permuted -/
noncomputable def nestF (e : Nat) (K : List (List Nat)) (qs : List Nat) : List (List (List Nat)) → Nat :=
  List.rec (motive := fun _ => List (List (List Nat)) → Nat) (fun As => List.rec (motive := fun _ => Nat) 0 (fun A _ _ => dotB e K A) As)
    (fun q _ ih As => List.rec (motive := fun _ => Nat) 0 (fun A As' _ => Nat.add (dotB e K A) (swp C.b C.m q (ih As'))) As) qs
/-- `sv` for a known sum of all tables -/
noncomputable def svF (s : Nat) (qs : List Nat) : Nat := List.rec (motive := fun _ => Nat) s (fun q _ ih => Nat.add s (swp C.b C.m q ih)) qs
variable {C}
theorem sum_idx (F : (Nat → Nat) × Nat → Nat) : sumG F C.idx = sumG (fun φ => sumN C.m fun t => F (φ, t)) C.fam := by
  unfold idx; rw [sumG_flatMap]; apply sumG_congr; intro φ; rw [sumG_map, sumG_range]
theorem rw_fast (h : C.Cap) {d : Nat} (hd : d ≤ C.m) {f : Nat → Nat} (hf : ∀ i, i < C.m → f i < 3) :
    dotB (C.m - d) (C.fam.map C.bt) ((C.fam.map C.bt).map (C.ba (code C.m f))) = C.rw_ d (code C.m f) := by
  rw [rw_eq h.vb d f hf, List.map_map, dotB_map]
  have e1 : ∀ φ : Nat → Nat, dotN (C.bt φ) (((C.ba (code C.m f) ∘ C.bt) φ).drop (C.m - d)) = pack C.b C.m fun f' => sumN C.m fun t => C.val φ t f * C.val φ (t + d) f' := fun φ => by
    show dotN (C.bt φ) ((((C.bt φ).map fun T => C.ext C.b T (code C.m f)) ++ (C.bt φ).map fun T => C.ext C.b T (code C.m f)).drop (C.m - d)) = _
    unfold bt
    rw [List.map_map, dotN_drop hd, pack_sumN]
    apply sumN_congr; intro t _
    show C.ext C.b (C.tb φ t) (code C.m f) * C.tb φ ((t + d) % C.m) = _
    have hb : ∀ f, C.val φ t f < 2 ^ C.b := fun f => Nat.lt_of_lt_of_le (val_lt _ _ _) (Nat.pow_le_pow_right (by decide) h.vb)
    rw [tb_eq h.vb, tb_eq h.vb, ext_eq (Nat.le_refl _) _ f hf, dig_pack C.b C.m _ (val_local φ t) hb f hf, Nat.mod_eq_of_lt (hb f), ← pack_smul]
    apply pack_congr; intro f'; rw [val_mod]
  rw [sumG_congr e1, ← pack_sumG]
  apply pack_congr; intro f'
  exact (sum_idx fun x => C.val x.1 x.2 f * C.val x.1 (x.2 + d) f').symm
theorem nest_fast (h : C.Cap) {d : Nat} (hd : d ≤ C.m) : ∀ (qs : List Nat), (∀ q, q ∈ qs → 0 < q ∧ q < 3) → ∀ (f : Nat → Nat), (∀ i, i < C.m → f i < 3) →
    C.nestF (C.m - d) (C.fam.map C.bt) qs ((C.pth qs (code C.m f)).map fun c => (C.fam.map C.bt).map (C.ba c)) = C.nest d qs (code C.m f)
  | [], _, f, hf => rw_fast h hd hf
  | q :: qs, hq, f, hf => by
    show dotB (C.m - d) (C.fam.map C.bt) ((C.fam.map C.bt).map (C.ba (code C.m f))) + swp C.b C.m q (C.nestF (C.m - d) (C.fam.map C.bt) qs ((C.pth qs (C.trc q (code C.m f))).map fun c => (C.fam.map C.bt).map (C.ba c))) = _
    rw [rw_fast h hd hf, trc_code hf, nest_fast h hd qs (fun q' h' => hq q' (by simp [h'])) _ fun i hi => tr_lt (hq q (by simp)).2 (hf i hi)]
    show _ = C.rw_ d (code C.m f) + swp C.b C.m q (force (C.trc q (code C.m f)) (C.nest d qs))
    rw [force_eq, trc_code hf]
/-- the sum of all tables does not depend on the distance -/
theorem r1_rot (d : Nat) (f : Nat → Nat) : C.r1 d f = C.r1 0 f := by
  unfold r1
  rw [sum_idx, sum_idx]
  apply sumG_congr; intro φ
  have h1 := sumN_rot (m := C.m) (g := d % C.m) (Nat.mod_lt _ (Nat.succ_pos _)) fun t => C.val φ t f
  show sumN C.m (fun t => C.val φ (t + d) f) = sumN C.m fun t => C.val φ (t + 0) f
  rw [show (fun t => C.val φ (t + 0) f) = fun t => C.val φ t f from rfl, ← h1]
  apply sumN_congr; intro t _
  show C.val φ (t + d) f = C.val φ ((d % C.m + t) % C.m) f
  rw [Nat.mod_add_mod, val_mod, Nat.add_comm]
theorem ns_rot (d : Nat) : ∀ (qs : List Nat) (f : Nat → Nat), C.ns d qs f = C.ns 0 qs f
  | [], f => r1_rot d f
  | q :: qs, f => by simp only [ns]; rw [r1_rot, ns_rot d qs]
theorem sv_rot (h : C.Cap) (d : Nat) : C.sv d path = C.sv 0 path := by
  rw [sv_eq h.vb d path path_ok (by simpa [path] using h.n2), sv_eq h.vb 0 path path_ok (by simpa [path] using h.n2)]
  apply pack_congr; intro f; exact ns_rot d path f
theorem su_fast : sumR (fun B => sumR (fun T => T) B) (C.fam.map C.bt) = C.su 0 := by
  unfold su
  rw [sumR_eq, sumR_eq, sumG_map, sum_idx]
  apply sumG_congr; intro φ
  show sumR (fun T => T) ((List.range C.m).map fun t => C.tb φ t) = _
  rw [sumR_eq, sumG_map, sumG_range]; rfl
theorem svF_eq (qs : List Nat) : C.svF (C.su 0) qs = C.sv 0 qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih => show C.su 0 + swp C.b C.m q (C.svF (C.su 0) qs) = _; rw [ih]; rfl
/-- the crossings -/
theorem cl_fast (d : Nat) {f : Nat → Nat} (hf : ∀ i, i < C.m → f i < 3) : DC.crN (code C.m f) (C.cl d) 0 = C.cro d (code C.m f) := by
  rw [cro_eq d f hf]
  have e0 : DC.crN (code C.m f) (C.cl d) 0 = sumG (fun i => sumK C.m fun j => bif X C.m d i j then msk C.b j (uncode (code C.m f) i) C.M C.m else 0) (List.range C.m) := by
    have := DC.crN_eq (code C.m f) (fun i q => sumK C.m fun j => bif X C.m d i j then msk C.b j q C.M C.m else 0) C.m 0
    rw [← List.range_eq_range'] at this; exact this
  rw [e0, sumG_range]
  have e1 : ∀ f' : Nat → Nat, C.M * crel C.m d f f' = sumN C.m fun i => sumN C.m fun j => bif X C.m d i j then sel j (f i) (fun _ => C.M) f' else 0 := fun f' => by
    unfold crel; rw [← sumN_mul]
    apply sumN_congr; intro i _
    rw [← sumN_mul]
    apply sumN_congr; intro j _
    have e : (f i == f' j) = Nat.beq (f' j) (f i) := by rw [Bool.beq_comm]; rfl
    rw [e]; unfold sel
    cases X C.m d i j <;> cases Nat.beq (f' j) (f i) <;> simp
  rw [pack_congr e1, pack_sumN]
  apply sumN_congr; intro i hi
  rw [sumK_eq, pack_sumN]
  apply sumN_congr; intro j hj
  rw [uncode_code hf i hi]
  cases X C.m d i j
  · show 0 = pack C.b C.m fun _ => 0
    rw [pack_const, Nat.zero_mul]
  · exact msk_eq C.b C.M (hf i hi) C.m hj
end FC

/-! ### Marks from bits -/
/-- the bits of a number as digits of `b` bits -/
noncomputable def spr (b d : Nat) : Nat → Nat := Nat.rec (motive := fun _ => Nat → Nat) (fun X => Nat.mod X 2) (fun d ih X =>
  bif Nat.beq X 0 then 0 else join b d (force (Nat.mod X (Nat.pow 2 (Nat.pow 3 d))) ih) (force (Nat.mod (Nat.shiftRight X (Nat.pow 3 d)) (Nat.pow 2 (Nat.pow 3 d))) ih) (force (Nat.shiftRight (Nat.shiftRight X (Nat.pow 3 d)) (Nat.pow 3 d)) ih)) d
theorem dig_zero (b : Nat) : ∀ (d : Nat) (f : Nat → Nat), dig b d 0 f = 0
  | 0, _ => Nat.zero_mod _
  | d + 1, f => by
    have h := dig_upd b d 0 f (f d)
    rw [upd_self] at h
    rw [h]
    split <;> simp [dig_zero b d f]
theorem spr_eq (b : Nat) : ∀ d X, spr b d X = pack b d fun f => dig 1 d X f
  | 0, X => rfl
  | d + 1, X => by
    show (bif Nat.beq X 0 then 0 else join b d (force (X % 2 ^ 3 ^ d) (spr b d)) (force ((X >>> 3 ^ d) % 2 ^ 3 ^ d) (spr b d)) (force ((X >>> 3 ^ d) >>> 3 ^ d) (spr b d))) = _
    cases h : Nat.beq X 0 with
    | true =>
      rw [Nat.eq_of_beq_eq_true h]
      show 0 = _
      rw [pack_congr fun f => dig_zero 1 (d + 1) f, pack_const, Nat.zero_mul]
    | false =>
      have hW : W 1 d = 2 ^ 3 ^ d := by show 2 ^ (1 * 3 ^ d) = _; rw [Nat.one_mul]
      show join b d _ _ _ = _
      rw [force_eq, force_eq, force_eq, spr_eq b d, spr_eq b d, spr_eq b d, join_eq, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, ← hW]
      simp only [pack, dig_upd]
end BookCrossing.Cyclic
