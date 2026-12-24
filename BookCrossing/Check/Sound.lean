import BookCrossing.Check.Certificate
/-! Soundness of the fast rows. -/
namespace BookCrossing.Check
open BookCrossing
open BookCrossing.Num (W W_pos Wm upd pack join ones expand pack_add pack_smul pack_ones pack_const pack_congr pack_expand K ind okN okN_or okN_one Local sumN sumN_congr sumN_add sumN_zero sumN_comm sumN_le sumN_const pack_sumN look_ind cnt)

/-- `∑` over a list -/
def sumG {ι : Type} (F : ι → Nat) : List ι → Nat
  | [] => 0
  | a :: L => F a + sumG F L
theorem sumG_add {ι : Type} (F G : ι → Nat) : ∀ L, sumG (fun φ => F φ + G φ) L = sumG F L + sumG G L
  | [] => rfl
  | φ :: L => by simp only [sumG, sumG_add F G L]; omega
theorem pack_sumG {ι : Type} (b d : Nat) (F : ι → (Nat → Nat) → Nat) : ∀ L, pack b d (fun f => sumG (fun φ => F φ f) L) = sumG (fun φ => pack b d (F φ)) L
  | [] => by simp only [sumG]; rw [pack_const]; simp
  | φ :: L => by simp only [sumG]; rw [pack_add, pack_sumG b d F L]
theorem sumG_congr {ι : Type} {F G : ι → Nat} (h : ∀ a, F a = G a) (L : List ι) : sumG F L = sumG G L := by
  have : F = G := funext h
  rw [this]

theorem dot_eq (m : Nat) (s : Nat → Bool) (l : Fn → Nat) (X : Fn → Nat) : ∀ L : List Fn,
    dot (L.map fun φ => (φ.w, φ.e, X φ)) (ress m s (L.map Fn.w) (L.map l)) = sumG (fun φ => φ.e * fld φ.w m (l φ) s * X φ) L
  | [] => rfl
  | φ :: L => by
    show φ.e * (res φ.w m (l φ) s % 2 ^ φ.w) * X φ + dot (L.map fun φ => (φ.w, φ.e, X φ)) (ress m s (L.map Fn.w) (L.map l)) = _
    rw [res_mod, dot_eq m s l X L]; rfl
theorem dotc_eq (m : Nat) (s : Nat → Bool) (l : Fn → Nat) (k : Fn → Nat) : ∀ L : List Fn,
    dotc (L.map fun φ => (φ.w, k φ)) (ress m s (L.map Fn.w) (L.map l)) = sumG (fun φ => k φ * (2 ^ φ.w - fld φ.w m (l φ) s)) L
  | [] => rfl
  | φ :: L => by
    show k φ * (2 ^ φ.w - res φ.w m (l φ) s % 2 ^ φ.w) + dotc (L.map fun φ => (φ.w, k φ)) (ress m s (L.map Fn.w) (L.map l)) = _
    rw [res_mod, dotc_eq m s l k L]; rfl

theorem two_o (φ : Fn) : 2 ^ φ.w = 2 * φ.o := by show 2 ^ (φ.v + 1) = 2 * 2 ^ φ.v; rw [Nat.pow_succ]; omega

theorem look_addR (w : Nat → Nat) : ∀ (d a : Nat) (s : Nat → Bool), look d (addR w d a) s = a + sumN d fun i => bif s i then w i else 0
  | 0, a, s => rfl
  | d + 1, a, s => by
    show look d (bif s d then addR w d (a + w d) else addR w d a) s = a + (sumN d (fun i => bif s i then w i else 0) + bif s d then w d else 0)
    cases s d
    · show look d (addR w d a) s = _
      rw [look_addR w d a s]; simp only [Bool.cond_false]; omega
    · show look d (addR w d (a + w d)) s = _
      rw [look_addR w d _ s]; simp only [Bool.cond_true]; omega

theorem rowK_eq (m b g h q i : Nat) (hq : q < 3) : ∀ n, rowK m b g h q i n = pack b m fun f' => sumN n fun j => bif K g h i j then look m (ind m j) (part f' q) else 0
  | 0 => by simp only [sumN]; rw [pack_const]; simp [rowK]
  | n + 1 => by
    simp only [sumN]
    rw [pack_add, ← rowK_eq m b g h q i hq n]
    show rowK m b g h q i n + _ = _
    congr 1
    cases K g h i n
    · simp only [Bool.cond_false]; rw [pack_const]; simp
    · exact (pack_expand b q hq m (ind m n)).symm

/-- crossings on page `q` -/
def cq (m g h : Nat) (f f' : Nat → Nat) (q : Nat) : Nat :=
  sumN m fun i => bif f i == q then (sumN m fun j => bif K g h i j then look m (ind m j) (part f' q) else 0) else 0

theorem cq_sum (m g h : Nat) (f f' : Nat → Nat) (hf : ∀ i, i < m → f i < 3) : cq m g h f f' 0 + (cq m g h f f' 1 + cq m g h f f' 2) = cnt m g h f f' := by
  simp only [cq, cnt]
  rw [← sumN_add, ← sumN_add]
  apply sumN_congr
  intro i hi
  have key : ∀ q, f i = q → (sumN m fun j => bif K g h i j then look m (ind m j) (part f' q) else 0) = sumN m fun j => bif (f i == f' j) && K g h i j then 1 else 0 := by
    intro q hq
    apply sumN_congr
    intro j hj
    rw [look_ind m j hj, hq]
    show (bif K g h i j then (bif f' j == q then 1 else 0) else 0) = _
    have e : (f' j == q) = (q == f' j) := BEq.comm
    rw [e]
    cases q == f' j <;> cases K g h i j <;> rfl
  have h3 := hf i hi
  match hx : f i, h3 with
  | 0, _ => have := key 0 hx; rw [hx] at this; rw [← this]; exact Nat.add_zero _
  | 1, _ => have := key 1 hx; rw [hx] at this; rw [← this]; exact Nat.zero_add _
  | 2, _ => have := key 2 hx; rw [hx] at this; rw [← this]; exact (Nat.zero_add _).trans (Nat.zero_add _)

theorem sumN_le_const {n c : Nat} {F : Nat → Nat} (h : ∀ i, i < n → F i ≤ c) : sumN n F ≤ n * c := by
  rw [← sumN_const]; exact sumN_le h

theorem cq_le (m g h : Nat) (f f' : Nat → Nat) : cq m g h f f' 0 + (cq m g h f f' 1 + cq m g h f f' 2) ≤ m * m := by
  simp only [cq]
  rw [← sumN_add, ← sumN_add]
  apply sumN_le_const
  intro i _
  have key : ∀ q, (sumN m fun j => bif K g h i j then look m (ind m j) (part f' q) else 0) ≤ m := by
    intro q
    have := sumN_le_const (n := m) (c := 1) (F := fun j => bif K g h i j then look m (ind m j) (part f' q) else 0) fun j hj => by
      simp only [look_ind m j hj]
      cases K g h i j <;> cases part f' q j <;> decide
    omega
  have a0 := key 0; have a1 := key 1; have a2 := key 2
  by_cases e0 : f i = 0
  · rw [e0]; exact a0
  · by_cases e1 : f i = 1
    · rw [e1]; show 0 + (_ + 0) ≤ m; rw [Nat.zero_add]; exact a1
    · by_cases e2 : f i = 2
      · rw [e2]; show 0 + (0 + _) ≤ m; rw [Nat.zero_add, Nat.zero_add]; exact a2
      · have b0 : (f i == 0) = false := by simp [e0]
        have b1 : (f i == 1) = false := by simp [e1]
        have b2 : (f i == 2) = false := by simp [e2]
        rw [b0, b1, b2]; exact Nat.zero_le _

namespace Cert
variable (C : Cert)

theorem look_tC (g h : Nat) (f : Nat → Nat) (q : Nat) (hq : q < 3) : look C.m (C.tC g h q) (part f q) = pack (C.c + 1) C.m fun f' => cq C.m g h f f' q := by
  rw [tC, look_addR, Nat.zero_add]
  simp only [cq]
  rw [pack_sumN]
  apply sumN_congr
  intro i _
  show (bif f i == q then _ else _) = _
  cases f i == q
  · simp only [Bool.cond_false]; rw [pack_const]; simp
  · simp only [Bool.cond_true]; exact rowK_eq _ _ _ _ _ _ hq _

/-- digits of the entries of the first kind -/
def dT (g h : Nat) (f f' : Nat → Nat) (q : Nat) : Nat :=
  sumG (fun φ => φ.e * φ.a C.m g f q * (6 * φ.o - φ.A C.m h f')) C.Lt + sumG (fun φ => 3 * φ.o * φ.e * (2 * φ.o - φ.a C.m g f q)) C.Lt
def dS (g h : Nat) (f f' : Nat → Nat) (q : Nat) : Nat :=
  sumG (fun φ => φ.e * φ.a C.m g f q * (φ.A C.m h f' + 4 * φ.o - 3 * φ.a C.m h f' q)) C.Ls + sumG (fun φ => 4 * φ.o * φ.e * (2 * φ.o - φ.a C.m g f q)) C.Ls

theorem look_tT (g h : Nat) (f : Nat → Nat) (q : Nat) : look C.m (C.tT g h q) (part f q) = pack (C.c + 1) C.m fun f' => C.dT g h f f' q := by
  rw [tT, look_tree _ _ _ _ _ (by rw [List.length_map, List.length_map])]
  show dot _ _ + dotc _ _ * ones (C.c + 1) C.m = _
  rw [dot_eq C.m (part f q) (fun φ => φ.lit q g) (fun φ => φ.XT C.m (C.c + 1) h) C.Lt, dotc_eq C.m (part f q) (fun φ => φ.lit q g) (fun φ => Nat.mul (Nat.mul 3 φ.o) φ.e) C.Lt]
  simp only [dT]
  rw [pack_add, pack_const, pack_sumG]
  congr 1
  · apply sumG_congr; intro φ
    rw [Fn.XT_eq, ← pack_smul]; rfl
  · congr 1; apply sumG_congr; intro φ; rw [two_o]; rfl

theorem look_tS (g h : Nat) (f : Nat → Nat) (q : Nat) (hq : q < 3) : look C.m (C.tS g h q) (part f q) = pack (C.c + 1) C.m fun f' => C.dS g h f f' q := by
  rw [tS, look_tree _ _ _ _ _ (by rw [List.length_map, List.length_map])]
  show dot _ _ + dotc _ _ * ones (C.c + 1) C.m = _
  rw [dot_eq C.m (part f q) (fun φ => φ.lit q g) (fun φ => φ.XS C.m (C.c + 1) h q) C.Ls, dotc_eq C.m (part f q) (fun φ => φ.lit q g) (fun φ => Nat.mul (Nat.mul 4 φ.o) φ.e) C.Ls]
  simp only [dS]
  rw [pack_add, pack_const, pack_sumG]
  congr 1
  · apply sumG_congr; intro φ
    rw [Fn.XS_eq _ _ _ _ _ hq, ← pack_smul]; rfl
  · congr 1; apply sumG_congr; intro φ; rw [two_o]; rfl

theorem sumY_eq (m b h : Nat) : ∀ L : List Fn, sumY m b h L = sumG (fun φ => 3 * φ.o * φ.e * φ.Y m b h) L
  | [] => rfl
  | φ :: L => by
    show 3 * φ.o * φ.e * φ.Y m b h + sumY m b h L = _
    rw [sumY_eq m b h L]; rfl

theorem stat_eq (h : Nat) : C.stat h = pack (C.c + 1) C.m fun f' => sumG (fun φ => 3 * φ.o * φ.e * φ.A C.m h f') C.Lt + C.shift := by
  show sumY C.m (C.c + 1) h C.Lt + C.shift * ones (C.c + 1) C.m = _
  rw [sumY_eq, pack_add, pack_const, pack_sumG]
  congr 1
  apply sumG_congr; intro φ
  rw [Fn.Y_eq, ← pack_smul]

/-- digits of the entries for page `q` -/
def dL (g h : Nat) (f f' : Nat → Nat) (q : Nat) : Nat := C.M * cq C.m g h f f' q + (C.dS g h f f' q + C.dT g h f f' q)

theorem look_zipR {α β γ : Type} (F : α → β → γ) : ∀ (d : Nat) (a : T α d) (b : T β d) (s : Nat → Bool), look d (leaf.zipR F d a b) s = F (look d a s) (look d b s)
  | 0, _, _, _ => rfl
  | d + 1, a, b, s => by
    show look d (bif s d then leaf.zipR F d a.2 b.2 else leaf.zipR F d a.1 b.1) s = F (look d (bif s d then a.2 else a.1) s) (look d (bif s d then b.2 else b.1) s)
    cases s d <;> exact look_zipR F d _ _ s

theorem leaf_eq (g h : Nat) (f : Nat → Nat) (q t : Nat) (hq : q < 3) (ht : C.tT g h t = C.tT g h q) :
    look C.m (C.leaf g h q t) (part f q) = (pack (C.c + 1) C.m (fun f' => C.dL g h f f' q), pack (C.c + 1) C.m fun f' => cq C.m g h f f' q) := by
  rw [leaf, look_zipR, look_zipR, ht, look_tC C g h f q hq, look_tS C g h f q hq, look_tT C g h f q]
  simp only [dL]
  rw [pack_add, pack_add, pack_smul]; rfl

/-- all digits of a row -/
def D (g h : Nat) (f f' : Nat → Nat) : Nat :=
  C.dL g h f f' 0 + (C.dL g h f f' 1 + (C.dL g h f f' 2 + (sumG (fun φ => 3 * φ.o * φ.e * φ.A C.m h f') C.Lt + C.shift)))

theorem D_local (g h : Nat) (f : Nat → Nat) : Local C.m (C.D g h f) := by
  intro f1 f2 e
  have hA : ∀ φ : Fn, φ.A C.m h f1 = φ.A C.m h f2 := fun φ => φ.A_congr C.m h e
  have ha : ∀ (φ : Fn) q, φ.a C.m h f1 q = φ.a C.m h f2 q := fun φ q => φ.a_congr C.m h e q
  have hc : ∀ q, cq C.m g h f f1 q = cq C.m g h f f2 q := by
    intro q
    apply sumN_congr; intro i _
    have : (sumN C.m fun j => bif K g h i j then look C.m (ind C.m j) (part f1 q) else 0) = sumN C.m fun j => bif K g h i j then look C.m (ind C.m j) (part f2 q) else 0 := by
      apply sumN_congr; intro j _
      rw [look_congr C.m (ind C.m j) _ _ fun i hi => show part f1 q i = part f2 q i by simp only [part, e i hi]]
    rw [this]
  simp only [D, dL, dS, dT, hA, ha, hc]
end Cert

/-! ### The two positive semidefinite forms -/
namespace Fn
def val (φ : Fn) (m g : Nat) (f : Nat → Nat) : Int := (φ.A m g f : Int) - 3 * (φ.o : Int)
def dif (φ : Fn) (m g : Nat) (f : Nat → Nat) (p q : Nat) : Int := (φ.a m g f p : Int) - (φ.a m g f q : Int)
end Fn

def PT (m g : Nat) (f : Nat → Nat) (h : Nat) (f' : Nat → Nat) : List Fn → Int
  | [] => 0
  | φ :: L => (φ.e : Int) * (φ.val m g f * φ.val m h f') + PT m g f h f' L
def PS (m g : Nat) (f : Nat → Nat) (h : Nat) (f' : Nat → Nat) : List Fn → Int
  | [] => 0
  | φ :: L => (φ.e : Int) * (φ.dif m g f 0 1 * φ.dif m h f' 0 1 + (φ.dif m g f 0 2 * φ.dif m h f' 0 2 + φ.dif m g f 1 2 * φ.dif m h f' 1 2)) + PS m g f h f' L

theorem key_T (m g h : Nat) (f f' : Nat → Nat) : ∀ L : List Fn,
    ((sumG (fun φ => φ.e * φ.a m g f 0 * (6 * φ.o - φ.A m h f')) L + sumG (fun φ => 3 * φ.o * φ.e * (2 * φ.o - φ.a m g f 0)) L +
      (sumG (fun φ => φ.e * φ.a m g f 1 * (6 * φ.o - φ.A m h f')) L + sumG (fun φ => 3 * φ.o * φ.e * (2 * φ.o - φ.a m g f 1)) L +
      (sumG (fun φ => φ.e * φ.a m g f 2 * (6 * φ.o - φ.A m h f')) L + sumG (fun φ => 3 * φ.o * φ.e * (2 * φ.o - φ.a m g f 2)) L +
        sumG (fun φ => 3 * φ.o * φ.e * φ.A m h f') L)) : Nat) : Int) = 27 * (wsum L : Int) - PT m g f h f' L
  | [] => rfl
  | φ :: L => by
    have ih := key_T m g h f f' L
    have h0 := φ.a_lt m g f 0; have h1 := φ.a_lt m g f 1; have h2 := φ.a_lt m g f 2
    have hA := φ.A_le m h f'
    have w : wsum (φ :: L) = φ.e * (φ.o * φ.o) + wsum L := rfl
    have x : ((6 * φ.o - φ.A m h f' : Nat) : Int) = 6 * φ.o - φ.A m h f' := by omega
    have y0 : ((2 * φ.o - φ.a m g f 0 : Nat) : Int) = 2 * φ.o - φ.a m g f 0 := by omega
    have y1 : ((2 * φ.o - φ.a m g f 1 : Nat) : Int) = 2 * φ.o - φ.a m g f 1 := by omega
    have y2 : ((2 * φ.o - φ.a m g f 2 : Nat) : Int) = 2 * φ.o - φ.a m g f 2 := by omega
    have eA : (φ.A m g f : Int) = φ.a m g f 0 + (φ.a m g f 1 + φ.a m g f 2) := by simp only [Fn.A, Int.natCast_add]
    rw [w]
    simp only [sumG, PT, Fn.val, Int.natCast_add, Int.natCast_mul] at ih ⊢
    rw [x, y0, y1, y2, eA]
    simp only [Int.cast_ofNat_Int] at ih ⊢
    generalize (φ.a m g f 0 : Int) = a0
    generalize (φ.a m g f 1 : Int) = a1
    generalize (φ.a m g f 2 : Int) = a2
    generalize (φ.A m h f' : Int) = b
    generalize (φ.o : Int) = o
    generalize (φ.e : Int) = e
    grind

theorem key_S (m g h : Nat) (f f' : Nat → Nat) : ∀ L : List Fn,
    ((sumG (fun φ => φ.e * φ.a m g f 0 * (φ.A m h f' + 4 * φ.o - 3 * φ.a m h f' 0)) L + sumG (fun φ => 4 * φ.o * φ.e * (2 * φ.o - φ.a m g f 0)) L +
      (sumG (fun φ => φ.e * φ.a m g f 1 * (φ.A m h f' + 4 * φ.o - 3 * φ.a m h f' 1)) L + sumG (fun φ => 4 * φ.o * φ.e * (2 * φ.o - φ.a m g f 1)) L +
      (sumG (fun φ => φ.e * φ.a m g f 2 * (φ.A m h f' + 4 * φ.o - 3 * φ.a m h f' 2)) L + sumG (fun φ => 4 * φ.o * φ.e * (2 * φ.o - φ.a m g f 2)) L)) : Nat) : Int)
      = 24 * (wsum L : Int) - PS m g f h f' L
  | [] => rfl
  | φ :: L => by
    have ih := key_S m g h f f' L
    have h0 := φ.a_lt m g f 0; have h1 := φ.a_lt m g f 1; have h2 := φ.a_lt m g f 2
    have k0 := φ.a_lt m h f' 0; have k1 := φ.a_lt m h f' 1; have k2 := φ.a_lt m h f' 2
    have w : wsum (φ :: L) = φ.e * (φ.o * φ.o) + wsum L := rfl
    have eA : φ.A m h f' = φ.a m h f' 0 + (φ.a m h f' 1 + φ.a m h f' 2) := rfl
    have x0 : ((φ.A m h f' + 4 * φ.o - 3 * φ.a m h f' 0 : Nat) : Int) = (φ.a m h f' 0 + (φ.a m h f' 1 + φ.a m h f' 2)) + 4 * φ.o - 3 * φ.a m h f' 0 := by omega
    have x1 : ((φ.A m h f' + 4 * φ.o - 3 * φ.a m h f' 1 : Nat) : Int) = (φ.a m h f' 0 + (φ.a m h f' 1 + φ.a m h f' 2)) + 4 * φ.o - 3 * φ.a m h f' 1 := by omega
    have x2 : ((φ.A m h f' + 4 * φ.o - 3 * φ.a m h f' 2 : Nat) : Int) = (φ.a m h f' 0 + (φ.a m h f' 1 + φ.a m h f' 2)) + 4 * φ.o - 3 * φ.a m h f' 2 := by omega
    have y0 : ((2 * φ.o - φ.a m g f 0 : Nat) : Int) = 2 * φ.o - φ.a m g f 0 := by omega
    have y1 : ((2 * φ.o - φ.a m g f 1 : Nat) : Int) = 2 * φ.o - φ.a m g f 1 := by omega
    have y2 : ((2 * φ.o - φ.a m g f 2 : Nat) : Int) = 2 * φ.o - φ.a m g f 2 := by omega
    rw [w]
    simp only [sumG, PS, Fn.dif, Int.natCast_add, Int.natCast_mul] at ih ⊢
    rw [x0, x1, x2, y0, y1, y2]
    simp only [Int.cast_ofNat_Int] at ih ⊢
    generalize (φ.a m g f 0 : Int) = a0
    generalize (φ.a m g f 1 : Int) = a1
    generalize (φ.a m g f 2 : Int) = a2
    generalize (φ.a m h f' 0 : Int) = b0
    generalize (φ.a m h f' 1 : Int) = b1
    generalize (φ.a m h f' 2 : Int) = b2
    generalize (φ.o : Int) = o
    generalize (φ.e : Int) = e
    grind

theorem prod_ge {x y b : Int} (h1 : -b ≤ x) (h2 : x ≤ b) (h3 : -b ≤ y) (h4 : y ≤ b) : -(b * b) ≤ x * y := by
  have p := Int.mul_nonneg (a := b - x) (b := b - y) (by omega) (by omega)
  have q := Int.mul_nonneg (a := b + x) (b := b + y) (by omega) (by omega)
  have e1 : (b - x) * (b - y) = b * b - b * y - x * b + x * y := by grind
  have e2 : (b + x) * (b + y) = b * b + b * y + x * b + x * y := by grind
  omega

theorem PT_ge (m g h : Nat) (f f' : Nat → Nat) : ∀ L : List Fn, -(9 * (wsum L : Int)) ≤ PT m g f h f' L
  | [] => by show -(9 * (0 : Int)) ≤ 0; decide
  | φ :: L => by
    have ih := PT_ge m g h f f' L
    have h1 := φ.A_le m g f; have h2 := φ.A_le m h f'
    have w : wsum (φ :: L) = φ.e * (φ.o * φ.o) + wsum L := rfl
    have p := prod_ge (x := φ.val m g f) (y := φ.val m h f') (b := 3 * (φ.o : Int)) (by simp only [Fn.val]; omega) (by simp only [Fn.val]; omega) (by simp only [Fn.val]; omega) (by simp only [Fn.val]; omega)
    have q := Int.mul_le_mul_of_nonneg_left p (Int.natCast_nonneg φ.e)
    have e : (φ.e : Int) * -(3 * (φ.o : Int) * (3 * (φ.o : Int))) = -(9 * ((φ.e * (φ.o * φ.o) : Nat) : Int)) := by
      simp only [Int.natCast_mul]; generalize (φ.o : Int) = o; generalize (φ.e : Int) = e; grind
    rw [e] at q
    simp only [PT]; rw [w]; omega
theorem PS_ge (m g h : Nat) (f f' : Nat → Nat) : ∀ L : List Fn, -(12 * (wsum L : Int)) ≤ PS m g f h f' L
  | [] => by show -(12 * (0 : Int)) ≤ 0; decide
  | φ :: L => by
    have ih := PS_ge m g h f f' L
    have h0 := φ.a_lt m g f 0; have h1 := φ.a_lt m g f 1; have h2 := φ.a_lt m g f 2
    have k0 := φ.a_lt m h f' 0; have k1 := φ.a_lt m h f' 1; have k2 := φ.a_lt m h f' 2
    have w : wsum (φ :: L) = φ.e * (φ.o * φ.o) + wsum L := rfl
    have p1 := prod_ge (x := φ.dif m g f 0 1) (y := φ.dif m h f' 0 1) (b := 2 * (φ.o : Int)) (by simp only [Fn.dif]; omega) (by simp only [Fn.dif]; omega) (by simp only [Fn.dif]; omega) (by simp only [Fn.dif]; omega)
    have p2 := prod_ge (x := φ.dif m g f 0 2) (y := φ.dif m h f' 0 2) (b := 2 * (φ.o : Int)) (by simp only [Fn.dif]; omega) (by simp only [Fn.dif]; omega) (by simp only [Fn.dif]; omega) (by simp only [Fn.dif]; omega)
    have p3 := prod_ge (x := φ.dif m g f 1 2) (y := φ.dif m h f' 1 2) (b := 2 * (φ.o : Int)) (by simp only [Fn.dif]; omega) (by simp only [Fn.dif]; omega) (by simp only [Fn.dif]; omega) (by simp only [Fn.dif]; omega)
    have q := Int.mul_le_mul_of_nonneg_left (Int.add_le_add p1 (Int.add_le_add p2 p3)) (Int.natCast_nonneg φ.e)
    have e : (φ.e : Int) * (-(2 * (φ.o : Int) * (2 * (φ.o : Int))) + (-(2 * (φ.o : Int) * (2 * (φ.o : Int))) + -(2 * (φ.o : Int) * (2 * (φ.o : Int))))) = -(12 * ((φ.e * (φ.o * φ.o) : Nat) : Int)) := by
      simp only [Int.natCast_mul]; generalize (φ.o : Int) = o; generalize (φ.e : Int) = e; grind
    rw [e] at q
    simp only [PS]; rw [w]; omega

namespace Cert
variable (C : Cert)
/-- the form of the certificate -/
def P (g : Nat) (f : Nat → Nat) (h : Nat) (f' : Nat → Nat) : Int := PT C.m g f h f' C.Lt + PS C.m g f h f' C.Ls

theorem D_int {E : Nat} (hc : C.cap E = true) (g h : Nat) (f f' : Nat → Nat) :
    (C.D g h f f' : Int) = 2 ^ C.c + C.M * ((cq C.m g h f f' 0 + (cq C.m g h f f' 1 + cq C.m g h f f' 2) : Nat) : Int) - C.lam - C.P g f h f' := by
  simp only [cap, Bool.and_eq_true] at hc
  have h1 : C.lam + (27 * wsum C.Lt + 24 * wsum C.Ls) ≤ 2 ^ C.c := Nat.le_of_ble_eq_true hc.1
  have h2 : C.shift = 2 ^ C.c - (C.lam + (27 * wsum C.Lt + 24 * wsum C.Ls)) := rfl
  have kT := key_T C.m g h f f' C.Lt
  have kS := key_S C.m g h f f' C.Ls
  have h4 : ((2 ^ C.c : Nat) : Int) = 2 ^ C.c := by simp
  rw [← h4]
  simp only [D, dL, dS, dT, P, Int.natCast_add, Int.natCast_mul] at kT kS ⊢
  rw [h2]
  have h5 : ((2 ^ C.c - (C.lam + (27 * wsum C.Lt + 24 * wsum C.Ls)) : Nat) : Int) = ((2 ^ C.c : Nat) : Int) - (C.lam + (27 * wsum C.Lt + 24 * wsum C.Ls)) := by omega
  rw [h5]
  rw [Int.mul_add, Int.mul_add]
  omega

theorem D_lt {E : Nat} (hc : C.cap E = true) (g h : Nat) (f f' : Nat → Nat) : C.D g h f f' + E < 2 ^ (C.c + 1) := by
  have h1 := C.D_int hc g h f f'
  simp only [cap, Bool.and_eq_true] at hc
  have h2 : (C.M * (C.m * C.m) + 12 * (wsum C.Lt + wsum C.Ls)) + E < 2 ^ C.c := Nat.le_of_ble_eq_true hc.2
  have h3 := PT_ge C.m g h f f' C.Lt
  have h4 := PS_ge C.m g h f f' C.Ls
  have h5 : C.M * (cq C.m g h f f' 0 + (cq C.m g h f f' 1 + cq C.m g h f f' 2)) ≤ C.M * (C.m * C.m) := Nat.mul_le_mul_left _ (cq_le C.m g h f f')
  have h6 : ((2 ^ C.c : Nat) : Int) = 2 ^ C.c := by simp
  rw [← h6, ← Int.natCast_mul] at h1
  have h7 : 2 ^ (C.c + 1) = 2 * 2 ^ C.c := by rw [Nat.pow_succ]; omega
  rw [h7]
  simp only [P] at h1
  omega

/-- soundness of a row: `R` is the computed sum of the entries of the three pages, `Ex` an additional term, `Mk` a mask -/
theorem row_sound {E : Nat} (hc : C.cap E = true) (g h : Nat) (f : Nat → Nat) (hf : ∀ i, i < C.m → f i < 3) (Ex Mk : (Nat → Nat) → Nat)
    (lE : Local C.m Ex) (lM : Local C.m Mk) (hE : ∀ f', Ex f' ≤ E) (hM : ∀ f', Mk f' < 2 ^ (C.c + 1))
    (hr : okN C.top (Nat.lor (Nat.add (Nat.add (pack (C.c + 1) C.m (fun f' => C.dL g h f f' 0)) (Nat.add (pack (C.c + 1) C.m (fun f' => C.dL g h f f' 1))
      (Nat.add (pack (C.c + 1) C.m (fun f' => C.dL g h f f' 2)) (C.stat h)))) (pack (C.c + 1) C.m Ex)) (pack (C.c + 1) C.m Mk)) = true)
    (f' : Nat → Nat) (hf' : ∀ i, i < C.m → f' i < 3) :
    (C.lam : Int) + C.P g f h f' ≤ C.M * (cnt C.m g h f f' : Int) + (Ex f' : Int) ∨ 2 ^ C.c ≤ Mk f' := by
  rw [stat_eq] at hr
  have e : Nat.add (Nat.add (pack (C.c + 1) C.m (fun f' => C.dL g h f f' 0)) (Nat.add (pack (C.c + 1) C.m (fun f' => C.dL g h f f' 1))
      (Nat.add (pack (C.c + 1) C.m (fun f' => C.dL g h f f' 2)) (pack (C.c + 1) C.m fun f' => sumG (fun φ => 3 * φ.o * φ.e * φ.A C.m h f') C.Lt + C.shift))))
      (pack (C.c + 1) C.m Ex) = pack (C.c + 1) C.m fun f' => C.D g h f f' + Ex f' := by
    simp only [D, pack_add]; rfl
  rw [e] at hr
  have h1 := okN_or (c := C.c) (d := C.m) (F := fun f' => C.D g h f f' + Ex f') (G := Mk)
    (fun f1 f2 e => by show C.D g h f f1 + Ex f1 = C.D g h f f2 + Ex f2; rw [C.D_local g h f f1 f2 e, lE f1 f2 e]) lM
    (fun f' => by have := C.D_lt hc g h f f'; have := hE f'; show C.D g h f f' + Ex f' < _; omega) hM hr f' hf'
  rcases h1 with h1 | h1
  · left
    have h2 := C.D_int hc g h f f'
    rw [cq_sum C.m g h f f' hf] at h2
    have h4 : ((2 ^ C.c : Nat) : Int) = 2 ^ C.c := by simp
    rw [← h4] at h2
    have h1' : 2 ^ C.c ≤ C.D g h f f' + Ex f' := h1
    omega
  · exact Or.inr h1

/-- soundness of the plain check -/
theorem check_sound (hc : C.cap 0 = true) (hT : ∀ φ, φ ∈ C.Lt → ∀ q g, φ.lit q g = φ.lit 0 g) {g h : Nat} (hk : C.check g h = true) (f f' : Nat → Nat)
    (hf : ∀ i, i < C.m → f i < 3) (hf' : ∀ i, i < C.m → f' i < 3) : (C.lam : Int) + C.P g f h f' ≤ C.M * (cnt C.m g h f f' : Int) := by
  have h0 := all3_sound _ C.m _ _ _ hk f hf
  have ht : ∀ q, C.tT g h 0 = C.tT g h q := by
    intro q
    have : (C.Lt.map fun φ => φ.lit 0 g) = C.Lt.map fun φ => φ.lit q g := List.map_congr_left fun φ hφ => (hT φ hφ q g).symm
    simp only [tT, this]
  rw [C.leaf_eq g h f 0 0 (by decide) rfl, C.leaf_eq g h f 1 0 (by decide) (ht 1), C.leaf_eq g h f 2 0 (by decide) (ht 2)] at h0
  have h1 := C.row_sound hc g h f hf (fun _ => 0) (fun _ => 0) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ => Nat.le_refl _) (fun _ => Nat.pow_pos (by decide)) (by
    have z : pack (C.c + 1) C.m (fun _ => 0) = 0 := by rw [pack_const]; simp
    rw [z]
    have e : ∀ n : Nat, Nat.lor (Nat.add n 0) 0 = n := fun n => Nat.or_zero n
    rw [e]; exact h0) f' hf'
  rcases h1 with h1 | h1
  · simpa using h1
  · exact absurd h1 (Nat.not_le_of_lt (Nat.pow_pos (by decide)))
end Cert

end BookCrossing.Check
