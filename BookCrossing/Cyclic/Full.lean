import BookCrossing.Cyclic.Swap
import BookCrossing.Cyclic.Skip
import BookCrossing.Cyclic.Cluster
/-!
Certificates with arbitrary functions on the set of all types.
The form is `P(x, y) = ∑ U(h x) U(h y)`, summed over some functions `U`, all rotations and all permutations of the pages. The values of `U` are stored in packed tables.
For a type `x` the kernel computes the packed row of all numbers `M C(x, y) - P(x, y)` at once: every value `U(h x)` is multiplied by a whole table, and the six partial sums that belong to the
permutations of the pages are permuted with `swp`.
-/
namespace BookCrossing.Cyclic
open BookCrossing BookCrossing.Check
open BookCrossing.Num (W W_pos upd pack pack_lt pack_add pack_smul pack_const pack_congr pack_sumN ones ones_lt join join_eq Local local_upd split_mod split_div okN okN_one sumN sumN_congr sumN_comm sumN_mul sumN_add)

/-! ### Auxiliary functions for the kernel -/
/-- `F n`, where the kernel evaluates `n` first -/
noncomputable def force {α : Type} (n : Nat) (F : Nat → α) : α := Nat.rec (motive := fun _ => α) (F 0) (fun k _ => F (Nat.succ k)) n
theorem force_eq {α : Type} (n : Nat) (F : Nat → α) : force n F = F n := by cases n <;> rfl
noncomputable def sumR {ι : Type} (F : ι → Nat) (L : List ι) : Nat := List.rec (motive := fun _ => Nat) 0 (fun a _ ih => Nat.add (F a) ih) L
theorem sumR_eq {ι : Type} (F : ι → Nat) : ∀ L, sumR F L = sumG F L
  | [] => rfl
  | a :: L => by show F a + sumR F L = F a + sumG F L; rw [sumR_eq F L]
noncomputable def sumK (n : Nat) (F : Nat → Nat) : Nat := Nat.rec (motive := fun _ => Nat) 0 (fun i ih => Nat.add ih (F i)) n
theorem sumK_eq (F : Nat → Nat) : ∀ n, sumK n F = sumN n F
  | 0 => rfl
  | n + 1 => by show sumK n F + F n = sumN n F + F n; rw [sumK_eq F n]

/-! ### Tables -/
theorem dig_upd (b d X : Nat) (f : Nat → Nat) (x : Nat) : dig b (d + 1) X (upd f d x) = match x with
    | 0 => dig b d (X % W b d) f
    | 1 => dig b d (X / W b d % W b d) f
    | _ => dig b d (X / W b d / W b d) f := by
  have h : ∀ Y, dig b d Y (upd f d x) = dig b d Y f := fun Y => dig_congr b d Y _ _ fun i hi => upd_ne f (by omega) x
  show (match upd f d x d with
    | 0 => dig b d (X % W b d) (upd f d x)
    | 1 => dig b d (X / W b d % W b d) (upd f d x)
    | _ => dig b d (X / W b d / W b d) (upd f d x)) = _
  rw [upd_at, h, h, h]
/-- the lowest `v` bits of all digits -/
theorem land_dig {b v : Nat} (hv : v ≤ b) : ∀ d X, X &&& ((2 ^ v - 1) * ones b d) = pack b d fun f => dig b d X f % 2 ^ v
  | 0, X => by
    show X &&& ((2 ^ v - 1) * 1) = X % 2 ^ b % 2 ^ v
    rw [Nat.mul_one, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hv)]
  | d + 1, X => by
    have hW := W_pos b d
    have hp : 0 < 2 ^ v := Nat.pow_pos (by decide)
    have hvb : 2 ^ v ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hv
    have hl := ones_lt (b := b) (h := 2 ^ v - 1) (by omega) d
    have e1 : (2 ^ v - 1) * ones b (d + 1) = (2 ^ v - 1) * ones b d + W b d * ((2 ^ v - 1) * ones b d + W b d * ((2 ^ v - 1) * ones b d)) := by
      simp only [ones, join_eq]; generalize ones b d = o; generalize W b d = w; generalize 2 ^ v - 1 = h
      grind
    have e2 : X = X % W b d + W b d * (X / W b d % W b d + W b d * (X / W b d / W b d)) := by rw [Nat.mod_add_div, Nat.mod_add_div]
    have key : ∀ x, pack b d (fun f => dig b (d + 1) X (upd f d x) % 2 ^ v) = pack b d fun f => (match x with
        | 0 => dig b d (X % W b d) f
        | 1 => dig b d (X / W b d % W b d) f
        | _ => dig b d (X / W b d / W b d) f) % 2 ^ v := fun x => pack_congr fun f => by rw [dig_upd]
    simp only [pack]
    rw [key, key, key, e1]
    conv => lhs; rw [e2]
    rw [land_join (w := W b d) (b * 3 ^ d) rfl (Nat.mod_lt _ hW) hl, land_join (w := W b d) (b * 3 ^ d) rfl (Nat.mod_lt _ hW) hl, land_dig hv d, land_dig hv d, land_dig hv d]
    rfl

/-- Data of a certificate for `m = k + 3`: digits of `c + 1` bits, tables with values of `v` bits, common factor `M` of the crossings, weight `mu` of the cluster term, families of tables
(one table for every gap), bounds `u * q` for the diagonal with a table `qt` of numbers `q` of `w` bits, the types of the clusters, and the inequalities `(N, e, lam)`. -/
structure FC where
  k : Nat
  c : Nat
  v : Nat
  M : Nat
  mu : Nat
  fam : List (Nat → Nat)
  u : Nat
  w : Nat
  qt : Nat
  opt : List Opt
  sup : List (Nat × Nat × Nat)

namespace FC
variable (C : FC)
def m : Nat := C.k + 3
def b : Nat := C.c + 1
def o : Nat := Nat.pow 2 (Nat.sub C.v 1)
/-- all pairs of a family and a rotation -/
def idx : List ((Nat → Nat) × Nat) := C.fam.flatMap fun φ => (List.range C.m).map fun t => (φ, t)

/-- value of a table at the page function `f` -/
def val (φ : Nat → Nat) (g : Nat) (f : Nat → Nat) : Nat := dig C.b C.m (φ (g % C.m)) f % 2 ^ C.v
noncomputable def low (v : Nat) : Nat := Nat.mul (Nat.sub (Nat.pow 2 v) 1) (ones C.b C.m)
noncomputable def tb (φ : Nat → Nat) (g : Nat) : Nat := Nat.land (force (Nat.mod g C.m) φ) (C.low C.v)
/-- a block of 27 digits of a table -/
noncomputable def blk (φ : Nat → Nat) (g a : Nat) : Nat := Nat.mod (Nat.shiftRight (force (Nat.mod g C.m) φ) (Nat.mul C.b (Nat.mul 27 a))) (Nat.pow 2 (Nat.mul C.b 27))
noncomputable def ent (φ : Nat → Nat) (g a r : Nat) : Nat := Nat.mod (Nat.shiftRight (C.blk φ g a) (Nat.mul C.b r)) (Nat.pow 2 C.v)
/-- digit of a packed number -/
def ext (v X c : Nat) : Nat := Nat.mod (Nat.shiftRight X (Nat.mul C.b c)) (Nat.pow 2 v)

/-! ### Rows of the form -/
/-- packed row of the products for one permutation of the pages; `c = 27 a + r` is the index of the first page function -/
noncomputable def rw_ (d c : Nat) : Nat :=
  force (Nat.div c 27) fun a => force (Nat.mod c 27) fun r => sumR (fun x : (Nat → Nat) × Nat => Nat.mul (C.ent x.1 x.2 a r) (C.tb x.1 (Nat.add x.2 d))) C.idx
/-- index after the exchange of the pages 0 and `q` -/
def trc (q c : Nat) : Nat := code C.m fun i => tr q (uncode c i)
noncomputable def nest (d : Nat) (qs : List Nat) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun c => C.rw_ d c) (fun q _ ih c => Nat.add (C.rw_ d c) (swp C.b C.m q (force (C.trc q c) ih))) qs
/-- packed sums of all tables -/
noncomputable def su (d : Nat) : Nat := sumR (fun x : (Nat → Nat) × Nat => C.tb x.1 (Nat.add x.2 d)) C.idx
noncomputable def sv (d : Nat) (qs : List Nat) : Nat := List.rec (motive := fun _ => Nat) (C.su d) (fun q _ ih => Nat.add (C.su d) (swp C.b C.m q ih)) qs

def rv (d : Nat) (f f' : Nat → Nat) : Nat := sumG (fun x : (Nat → Nat) × Nat => C.val x.1 x.2 f * C.val x.1 (x.2 + d) f') C.idx
def nv (d : Nat) : List Nat → (Nat → Nat) → (Nat → Nat) → Nat
  | [], f, f' => C.rv d f f'
  | q :: qs, f, f' => C.rv d f f' + nv d qs (fun i => tr q (f i)) fun i => tr q (f' i)
def r1 (d : Nat) (f : Nat → Nat) : Nat := sumG (fun x : (Nat → Nat) × Nat => C.val x.1 (x.2 + d) f) C.idx
def ns (d : Nat) : List Nat → (Nat → Nat) → Nat
  | [], f => C.r1 d f
  | q :: qs, f => C.r1 d f + ns d qs fun i => tr q (f i)
/-- the form for the distance `d` -/
def e0 (d : Nat) (f f' : Nat → Nat) : Int := lsum (fun x : (Nat → Nat) × Nat => ((C.val x.1 x.2 f : Int) - C.o) * ((C.val x.1 (x.2 + d) f' : Int) - C.o)) C.idx
def np (d : Nat) : List Nat → (Nat → Nat) → (Nat → Nat) → Int
  | [], f, f' => C.e0 d f f'
  | q :: qs, f, f' => C.e0 d f f' + np d qs (fun i => tr q (f i)) fun i => tr q (f' i)
/-- the exchanges lead through all six permutations of the pages -/
def path : List Nat := [1, 2, 1, 2, 1]
def P0 (d : Nat) (f f' : Nat → Nat) : Int := C.np d path f f'

variable {C}
theorem val_lt (φ : Nat → Nat) (g : Nat) (f : Nat → Nat) : C.val φ g f < 2 ^ C.v := Nat.mod_lt _ (Nat.pow_pos (by decide))
theorem val_local (φ : Nat → Nat) (g : Nat) : Local C.m (C.val φ g) := fun f f' h => by unfold val; rw [dig_congr C.b C.m _ f f' h]
theorem tb_eq (hv : C.v ≤ C.b) (φ : Nat → Nat) (g : Nat) : C.tb φ g = pack C.b C.m (C.val φ g) := by
  unfold tb; rw [force_eq]; exact land_dig hv C.m _
theorem ext_eq {v : Nat} (hv : v ≤ C.b) (X : Nat) (f : Nat → Nat) (hf : ∀ i, i < C.m → f i < 3) : C.ext v X (code C.m f) = dig C.b C.m X f % 2 ^ v := by
  show X >>> (C.b * code C.m f) % 2 ^ v = _
  rw [dig_eq C.b C.m X f hf, Nat.shiftRight_eq_div_pow, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hv)]
theorem ent_eq' (hv : C.v ≤ C.b) (φ : Nat → Nat) (g : Nat) (f : Nat → Nat) (hf : ∀ i, i < C.m → f i < 3) : C.ent φ g (code C.m f / 27) (code C.m f % 27) = C.val φ g f := by
  have h := ext_eq (C := C) hv (φ (g % C.m)) f hf
  unfold val ent blk; rw [← h, force_eq]
  show (φ (g % C.m) >>> (C.b * (27 * (code C.m f / 27))) % 2 ^ (C.b * 27)) >>> (C.b * (code C.m f % 27)) % 2 ^ C.v = φ (g % C.m) >>> (C.b * code C.m f) % 2 ^ C.v
  generalize code C.m f = c
  generalize φ (g % C.m) = X
  have hr : c % 27 < 27 := Nat.mod_lt _ (by decide)
  have h1 : C.b * (c % 27) + C.b ≤ C.b * 27 := by
    have := Nat.mul_le_mul_left C.b (Nat.succ_le_of_lt hr); rw [Nat.mul_succ] at this; exact this
  have h2 := mod_div_mod (X >>> (C.b * (27 * (c / 27)))) C.b (c % 27) (C.b * 27) h1
  have h3 : ∀ y, y % 2 ^ C.v = y % 2 ^ C.b % 2 ^ C.v := fun y => (Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hv)).symm
  rw [h3, Nat.shiftRight_eq_div_pow (_ % _), h2, ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_add, ← h3]
  congr 2; rw [← Nat.mul_add, Nat.div_add_mod]

/-! ### What the rows contain -/
theorem pack_sumG {ι : Type} (b d : Nat) (F : ι → (Nat → Nat) → Nat) : ∀ L, pack b d (fun f => sumG (fun a => F a f) L) = sumG (fun a => pack b d (F a)) L
  | [] => by simp only [sumG]; rw [pack_const]; simp
  | a :: L => by simp only [sumG]; rw [pack_add b d (F a), pack_sumG b d F L]
theorem sumG_le_const {ι : Type} {F : ι → Nat} {B : Nat} (h : ∀ a, F a ≤ B) : ∀ L : List ι, sumG F L ≤ L.length * B
  | [] => Nat.zero_le _
  | a :: L => by
    simp only [sumG, List.length_cons, Nat.succ_mul]
    have := h a; have := sumG_le_const h L; omega
theorem local_tr {d : Nat} (q : Nat) {F : (Nat → Nat) → Nat} (h : Local d F) : Local d fun f => F fun i => tr q (f i) := fun f f' e => h _ _ fun i hi => by rw [e i hi]

theorem rv_local (d : Nat) (f : Nat → Nat) : Local C.m (C.rv d f) := by
  intro f1 f2 e; unfold rv
  apply sumG_congr; intro x; rw [val_local _ _ f1 f2 e]
theorem nv_local (d : Nat) : ∀ (qs : List Nat) (f : Nat → Nat), Local C.m (C.nv d qs f)
  | [], f => rv_local d f
  | q :: qs, f => fun f1 f2 e => by
    have h : C.nv d qs (fun i => tr q (f i)) (fun i => tr q (f1 i)) = C.nv d qs (fun i => tr q (f i)) (fun i => tr q (f2 i)) := local_tr q (nv_local d qs _) f1 f2 e
    simp only [nv]; rw [rv_local d f f1 f2 e, h]
theorem r1_local (d : Nat) : Local C.m (C.r1 d) := by
  intro f1 f2 e; unfold r1
  apply sumG_congr; intro x; rw [val_local _ _ f1 f2 e]
theorem ns_local (d : Nat) : ∀ qs : List Nat, Local C.m (C.ns d qs)
  | [] => r1_local d
  | q :: qs => fun f1 f2 e => by
    have h : C.ns d qs (fun i => tr q (f1 i)) = C.ns d qs (fun i => tr q (f2 i)) := local_tr q (ns_local d qs) f1 f2 e
    simp only [ns]; rw [r1_local d f1 f2 e, h]
theorem r1_le (d : Nat) (f : Nat → Nat) : C.r1 d f ≤ C.idx.length * 2 ^ C.v := sumG_le_const (fun _ => Nat.le_of_lt (val_lt _ _ _)) _
theorem ns_le (d : Nat) : ∀ (qs : List Nat) (f : Nat → Nat), C.ns d qs f ≤ (qs.length + 1) * (C.idx.length * 2 ^ C.v)
  | [], f => by simpa [ns] using r1_le (C := C) d f
  | q :: qs, f => by
    have h1 := r1_le (C := C) d f
    have h2 := ns_le d qs fun i => tr q (f i)
    simp only [ns, List.length_cons]; rw [Nat.succ_mul (qs.length + 1)]; omega
theorem rv_le (d : Nat) (f f' : Nat → Nat) : C.rv d f f' ≤ C.idx.length * (2 ^ C.v * 2 ^ C.v) := sumG_le_const (fun _ => Nat.mul_le_mul (Nat.le_of_lt (val_lt _ _ _)) (Nat.le_of_lt (val_lt _ _ _))) _
theorem nv_le (d : Nat) : ∀ (qs : List Nat) (f f' : Nat → Nat), C.nv d qs f f' ≤ (qs.length + 1) * (C.idx.length * (2 ^ C.v * 2 ^ C.v))
  | [], f, f' => by simpa [nv] using rv_le (C := C) d f f'
  | q :: qs, f, f' => by
    have h1 := rv_le (C := C) d f f'
    have h2 := nv_le d qs (fun i => tr q (f i)) fun i => tr q (f' i)
    simp only [nv, List.length_cons]; rw [Nat.succ_mul (qs.length + 1)]; omega

theorem tr_lt {q x : Nat} (hq : q < 3) (hx : x < 3) : tr q x < 3 := by
  unfold tr; cases Nat.beq x 0
  · cases Nat.beq x q
    · exact hx
    · exact Nat.zero_lt_succ 2
  · exact hq
theorem trc_code {q : Nat} {f : Nat → Nat} (hf : ∀ i, i < C.m → f i < 3) : C.trc q (code C.m f) = code C.m fun i => tr q (f i) := code_congr fun i hi => by rw [uncode_code hf i hi]
theorem rw_eq (hv : C.v ≤ C.b) (d : Nat) (f : Nat → Nat) (hf : ∀ i, i < C.m → f i < 3) : C.rw_ d (code C.m f) = pack C.b C.m (C.rv d f) := by
  unfold rw_ rv
  rw [force_eq, force_eq, sumR_eq, pack_sumG]
  apply sumG_congr; intro x
  show C.ent x.1 x.2 (code C.m f / 27) (code C.m f % 27) * C.tb x.1 (x.2 + d) = _
  rw [ent_eq' hv _ _ f hf, tb_eq hv, pack_smul]
theorem nest_eq (hv : C.v ≤ C.b) (d : Nat) : ∀ (qs : List Nat), (∀ q, q ∈ qs → 0 < q ∧ q < 3) → (qs.length + 1) * (C.idx.length * (2 ^ C.v * 2 ^ C.v)) < 2 ^ C.b →
    ∀ f : Nat → Nat, (∀ i, i < C.m → f i < 3) → C.nest d qs (code C.m f) = pack C.b C.m (C.nv d qs f)
  | [], _, _, f, hf => rw_eq hv d f hf
  | q :: qs, hq, hb, f, hf => by
    obtain ⟨h1, h2⟩ := hq q (by simp)
    have hb' : (qs.length + 1) * (C.idx.length * (2 ^ C.v * 2 ^ C.v)) < 2 ^ C.b := by
      simp only [List.length_cons] at hb; rw [Nat.succ_mul (qs.length + 1)] at hb; omega
    show C.rw_ d (code C.m f) + swp C.b C.m q (force (C.trc q (code C.m f)) (C.nest d qs)) = _
    rw [force_eq, trc_code hf, nest_eq hv d qs (fun q' h => hq q' (by simp [h])) hb' _ fun i hi => tr_lt h2 (hf i hi), rw_eq hv d f hf,
      swp_eq C.b h1 h2 _ (nv_local d qs _) fun f' => Nat.lt_of_le_of_lt (nv_le d qs _ f') hb', ← pack_add]
    rfl
theorem su_eq (hv : C.v ≤ C.b) (d : Nat) : C.su d = pack C.b C.m (C.r1 d) := by
  unfold su r1
  rw [sumR_eq, pack_sumG]
  apply sumG_congr; intro x
  exact tb_eq hv _ _
theorem sv_eq (hv : C.v ≤ C.b) (d : Nat) : ∀ (qs : List Nat), (∀ q, q ∈ qs → 0 < q ∧ q < 3) → (qs.length + 1) * (C.idx.length * 2 ^ C.v) < 2 ^ C.b → C.sv d qs = pack C.b C.m (C.ns d qs)
  | [], _, _ => su_eq hv d
  | q :: qs, hq, hb => by
    obtain ⟨h1, h2⟩ := hq q (by simp)
    have hb' : (qs.length + 1) * (C.idx.length * 2 ^ C.v) < 2 ^ C.b := by
      simp only [List.length_cons] at hb; rw [Nat.succ_mul (qs.length + 1)] at hb; omega
    show C.su d + swp C.b C.m q (C.sv d qs) = _
    rw [sv_eq hv d qs (fun q' h => hq q' (by simp [h])) hb', su_eq hv d, swp_eq C.b h1 h2 _ (ns_local d qs) fun f' => Nat.lt_of_le_of_lt (ns_le d qs f') hb', ← pack_add]
    rfl

/-! ### Products and sums -/
theorem np_nv (d : Nat) : ∀ (qs : List Nat) (f f' : Nat → Nat),
    C.np d qs f f' + (C.o * (C.ns 0 qs f : Int) + C.o * (C.ns d qs f' : Int)) = C.nv d qs f f' + ((qs.length + 1) * C.idx.length * (C.o * C.o) : Nat) := by
  have key : ∀ (f f' : Nat → Nat), C.e0 d f f' + (C.o * (C.r1 0 f : Int) + C.o * (C.r1 d f' : Int)) = C.rv d f f' + (C.idx.length * (C.o * C.o) : Nat) := by
    intro f f'
    unfold e0 r1 rv
    induction C.idx with
    | nil => simp [lsum, sumG]
    | cons x L ih =>
      simp only [lsum, sumG, List.length_cons, Nat.add_zero] at ih ⊢
      generalize (C.val x.1 x.2 f) = a at *
      generalize (C.val x.1 (x.2 + d) f') = b at *
      generalize lsum _ L = s at *
      generalize sumG _ L = s1 at *
      generalize sumG _ L = s2 at *
      generalize sumG _ L = s3 at *
      generalize C.o = o at *
      simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one] at ih ⊢
      grind
  intro qs
  induction qs with
  | nil => intro f f'; simpa [np, ns, nv] using key f f'
  | cons q qs ih =>
    intro f f'
    have h1 := key f f'
    have h2 := ih (fun i => tr q (f i)) fun i => tr q (f' i)
    have e : ((q :: qs).length + 1) * C.idx.length * (C.o * C.o) = (qs.length + 1) * C.idx.length * (C.o * C.o) + C.idx.length * (C.o * C.o) := by
      simp only [List.length_cons]; rw [Nat.succ_mul (qs.length + 1), Nat.add_mul]
    rw [e]
    simp only [np, ns, nv, Int.natCast_add, Int.mul_add] at *
    omega
theorem two_o (h : 0 < C.v) : 2 ^ C.v = 2 * C.o := by
  show 2 ^ C.v = 2 * 2 ^ (C.v - 1)
  rw [← Nat.pow_succ']; congr 1; omega
/-- the products do not exceed the linear terms -/
theorem nv_le_ns (h : 0 < C.v) (d : Nat) : ∀ (qs : List Nat) (f f' : Nat → Nat), C.nv d qs f f' ≤ C.o * C.ns 0 qs f + C.o * C.ns d qs f' := by
  have key : ∀ (f f' : Nat → Nat), C.rv d f f' ≤ C.o * C.r1 0 f + C.o * C.r1 d f' := by
    intro f f'
    unfold r1 rv
    have hl : ∀ x : (Nat → Nat) × Nat, C.val x.1 x.2 f * C.val x.1 (x.2 + d) f' ≤ C.o * C.val x.1 (x.2 + 0) f + C.o * C.val x.1 (x.2 + d) f' := by
      intro x
      have h1 := val_lt (C := C) x.1 x.2 f
      have h2 := val_lt (C := C) x.1 (x.2 + d) f'
      rw [two_o h] at h1 h2
      rw [Nat.add_zero]
      generalize C.val x.1 x.2 f = a at *
      generalize C.val x.1 (x.2 + d) f' = b at *
      generalize C.o = o at *
      have h3 := Nat.mul_le_mul_right b (Nat.le_of_lt h1)
      have h4 := Nat.mul_le_mul_left a (Nat.le_of_lt h2)
      have e1 : 2 * o * b = 2 * (o * b) := Nat.mul_assoc _ _ _
      have e2 : a * (2 * o) = 2 * (o * a) := by rw [Nat.mul_left_comm, Nat.mul_comm a o]
      omega
    induction C.idx with
    | nil => simp [sumG]
    | cons x L ih =>
      have := hl x
      simp only [sumG, Nat.mul_add] at *
      omega
  intro qs
  induction qs with
  | nil => intro f f'; exact key f f'
  | cons q qs ih =>
    intro f f'
    have h1 := key f f'
    have h2 := ih (fun i => tr q (f i)) fun i => tr q (f' i)
    simp only [ns, nv, Nat.mul_add]; omega
end FC
end BookCrossing.Cyclic
