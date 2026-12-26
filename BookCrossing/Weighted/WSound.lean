import BookCrossing.Weighted.Weights
/-! Soundness of the checks with weights. -/
namespace BookCrossing.Weighted
open BookCrossing.Cyclic
open BookCrossing BookCrossing.Check
open BookCrossing.Num (W W_pos upd pack ones pack_add pack_smul pack_ones pack_const pack_congr pack_lt okN okN_one Local K sumN sumN_congr sumN_add sumN_zero sumN_comm sumN_le sumN_const sumN_mul pack_sumN)

/-! ### Lists -/
theorem sumL_eq {ι : Type} (F : ι → Nat) : ∀ L, sumL F L = sumG F L
  | [] => rfl
  | t :: L => by
    show F t + sumL F L = F t + sumG F L
    rw [sumL_eq F L]
theorem lo3_eq (b d q : Nat) : ∀ xs, lo3 b d q xs = xs.map fun x => third b d x q
  | [] => rfl
  | x :: xs => by
    show third b d x q :: lo3 b d q xs = _
    rw [lo3_eq b d q xs]; rfl
theorem dotL_map {ι : Type} (F G : ι → Nat) : ∀ L : List ι, dotL (L.map F) (L.map G) = sumG (fun t => G t * F t) L
  | [] => rfl
  | t :: L => by
    show G t * F t + dotL (L.map F) (L.map G) = _
    rw [dotL_map F G L]; rfl
theorem pack_sub {b d : Nat} {F G : (Nat → Nat) → Nat} (h : ∀ f, G f ≤ F f) : pack b d F - pack b d G = pack b d fun f => F f - G f := by
  have e : pack b d F = pack b d (fun f => F f - G f) + pack b d G := by
    rw [← pack_add]; exact pack_congr fun f => by have := h f; omega
  omega

/-- values of `f` below `d`, values of `g` from `d` on -/
def mix (d : Nat) (f g : Nat → Nat) : Nat → Nat := fun i => if i < d then f i else g i
theorem mix_upd (d : Nat) (f g : Nat → Nat) : mix d f (upd g d (f d)) = mix (d + 1) f g := by
  funext i
  unfold mix upd
  rcases Nat.lt_trichotomy i d with h | h | h
  · rw [ite_eq_left h, ite_eq_left (by omega)]
  · subst h; rw [ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl, ite_eq_left (Nat.lt_succ_self _)]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
theorem all3g_sound {α : Type} (p : (Nat → Nat) → List Nat → α → α → α → Bool) (b : Nat) : ∀ (d : Nat) (g : Nat → Nat) (xs : List Nat) (x y z : T α d), all3g p b d g xs x y z = true →
    ∀ f : Nat → Nat, (∀ i, i < d → f i < 3) → p (mix d f g) (xs.map fun t => fld3 b d t f) (look d x (part f 0)) (look d y (part f 1)) (look d z (part f 2)) = true
  | 0, g, xs, _, _, _, h, f, _ => by
    have e1 : mix 0 f g = g := by funext i; unfold mix; rw [ite_eq_right (Nat.not_lt_zero _)]
    have e2 : (xs.map fun t => fld3 b 0 t f) = xs := by
      have : (fun t => fld3 b 0 t f) = fun t => t := by funext t; rfl
      rw [this, List.map_id']
    rw [e1, e2]; exact h
  | d + 1, g, xs, x, y, z, h, f, hf => by
    have h' : (all3g p b d (upd g d 0) (lo3 b d 0 xs) x.2 y.1 z.1 && (all3g p b d (upd g d 1) (lo3 b d 1 xs) x.1 y.2 z.1 && all3g p b d (upd g d 2) (lo3 b d 2 xs) x.1 y.1 z.2)) = true := h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h'
    have hr : ∀ i, i < d → f i < 3 := fun i hi => hf i (Nat.lt_succ_of_lt hi)
    have e : ∀ q, f d = q → (lo3 b d q xs).map (fun t => fld3 b d t f) = xs.map fun t => fld3 b (d + 1) t f := by
      intro q hq
      rw [lo3_eq, List.map_map]
      apply List.map_congr_left; intro t _
      show fld3 b d (third b d t q) f = fld3 b d (third b d t (f d)) f
      rw [hq]
    show p (mix (d + 1) f g) _ (look d (bif f d == 0 then x.2 else x.1) _) (look d (bif f d == 1 then y.2 else y.1) _) (look d (bif f d == 2 then z.2 else z.1) _) = true
    rw [← mix_upd, ← e _ rfl]
    have h3 := hf d (Nat.lt_succ_self d)
    match hx : f d, h3 with
    | 0, _ => exact all3g_sound p b d _ _ _ _ _ h'.1 f hr
    | 1, _ => exact all3g_sound p b d _ _ _ _ _ h'.2.1 f hr
    | 2, _ => exact all3g_sound p b d _ _ _ _ _ h'.2.2 f hr
theorem okT3_sound {b m n x : Nat} (h : okT3 b m n x = true) : x < W b m ∧ ∀ f, fld3 b m x f ≤ n := by
  have h' : (Nat.blt x (W b m) && (Nat.blt n (Nat.pow 2 b) && Nat.beq (Nat.land x (Nat.mul n (ones b m))) x)) = true := h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h'
  have h1 : x < W b m := Nat.le_of_ble_eq_true h'.1
  have h2 : n < 2 ^ b := Nat.le_of_ble_eq_true h'.2.1
  have h3 : x &&& (n * ones b m) = x := Nat.eq_of_beq_eq_true h'.2.2
  refine ⟨h1, fun f => ?_⟩
  have e : pack b m (fun f => fld3 b m x f &&& n) = x := by
    rw [← pack_and b m (fld3 b m x) (fun _ => n) (fun f => fld3_lt b m x f h1) (fun _ => h2), pack_fld3 b m x h1, pack_const]; exact h3
  have k := fld3_pack b m (fun f => fld3 b m x f &&& n) (fun f => Nat.lt_of_le_of_lt Nat.and_le_right h2) (fun f f' e => by show fld3 b m x f &&& n = fld3 b m x f' &&& n; rw [fld3_congr b m x f f' e]) (fun i => min (f i) 2) fun i _ => by omega
  rw [e, ← fld3_min] at k
  rw [k]; exact Nat.and_le_right

/-! ### Crossings with weights -/
variable {b m : Nat}
theorem rowW_eq (d i q : Nat) (hq : q < 3) {G : (Nat → Nat) → Nat} (hG : ∀ f, G f < 2 ^ b) : ∀ n, n ≤ m →
    rowW b m d i q (pack b m G) n = pack b m fun f' => sumN n fun j => bif X m d i j then (bif f' j == q then G f' else 0) else 0
  | 0, _ => by simp only [sumN]; rw [pack_const]; simp [rowW]
  | n + 1, h => by
    simp only [sumN]
    rw [pack_add, ← rowW_eq d i q hq hG n (by omega)]
    show rowW b m d i q (pack b m G) n + _ = _
    congr 1
    cases X m d i n
    · simp only [Bool.cond_false]; rw [pack_const]; simp
    · simp only [Bool.cond_true]; exact land_msk (by omega) hq hG
theorem crW_eq (d : Nat) (f : Nat → Nat) (hf : ∀ i, i < m → f i < 3) {G : (Nat → Nat) → Nat} (hG : ∀ f, G f < 2 ^ b) : ∀ n, n ≤ m →
    crW b m d (pack b m G) f n = pack b m fun f' => G f' * sumN n fun i => sumN m fun j => bif (f i == f' j) && X m d i j then 1 else 0
  | 0, _ => by simp only [sumN, Nat.mul_zero]; rw [pack_const]; simp [crW]
  | n + 1, h => by
    simp only [sumN, Nat.mul_add]
    rw [pack_add, ← crW_eq d f hf hG n (by omega)]
    show crW b m d (pack b m G) f n + sel (f n) _ _ _ = _
    congr 1
    have key : ∀ q, q < 3 → f n = q → rowW b m d n q (pack b m G) m = pack b m fun f' => G f' * sumN m fun j => bif (f n == f' j) && X m d n j then 1 else 0 := by
      intro q hq e
      rw [rowW_eq d n q hq hG m (Nat.le_refl _)]
      apply pack_congr; intro f'
      rw [← sumN_mul]
      apply sumN_congr; intro j _
      rw [e, show (f' j == q) = (q == f' j) from BEq.comm]
      cases q == f' j <;> cases X m d n j <;> simp
    have h3 := hf n (by omega)
    match hx : f n, h3 with
    | 0, _ => have := key 0 (by decide) hx; rw [hx] at this; exact this
    | 1, _ => have := key 1 (by decide) hx; rw [hx] at this; exact this
    | 2, _ => have := key 2 (by decide) hx; rw [hx] at this; exact this
theorem crW_congr (d R : Nat) {f g : Nat → Nat} : ∀ n, (∀ i, i < n → f i = g i) → crW b m d R f n = crW b m d R g n
  | 0, _ => rfl
  | n + 1, h => by
    show crW b m d R f n + sel (f n) _ _ _ = crW b m d R g n + sel (g n) _ _ _
    rw [crW_congr d R n fun i hi => h i (by omega), h n (by omega)]

/-! ### Upper bounds for the forms -/
theorem prod_le {x y b : Int} (h1 : -b ≤ x) (h2 : x ≤ b) (h3 : -b ≤ y) (h4 : y ≤ b) : x * y ≤ b * b := by
  have h := prod_ge (x := -x) (y := y) (b := b) (by omega) (by omega) h3 h4
  have e : -x * y = -(x * y) := by grind
  rw [e] at h; omega
theorem formT_le (f f' : Nat → Nat) : ∀ L : List It, (∀ t, t ∈ L → Good b m t) → lsum (formT b m f f') L ≤ 9 * (ws L : Int)
  | [], _ => by show (0 : Int) ≤ 9 * 0; decide
  | t :: L, h => by
    have ih := formT_le f f' L fun a ha => h a (by simp [ha])
    have g := h t (by simp)
    have k0 := g.lY (part f' 0); have k1 := g.lY (part f' 1); have k2 := g.lY (part f' 2)
    have l0 := g.lX (part f 0); have l1 := g.lX (part f 1); have l2 := g.lX (part f 2)
    have w : ws (t :: L) = t.e * (t.o * t.o) + ws L := rfl
    have p := prod_le (x := vT b m t.o t.X f) (y := vT b m t.o t.Y f') (b := 3 * (t.o : Int)) (by simp only [vT, tv]; omega) (by simp only [vT, tv]; omega) (by simp only [vT, tv]; omega) (by simp only [vT, tv]; omega)
    have q := Int.mul_le_mul_of_nonneg_left p (Int.natCast_nonneg t.e)
    have e : (t.e : Int) * (3 * (t.o : Int) * (3 * (t.o : Int))) = 9 * ((t.e * (t.o * t.o) : Nat) : Int) := by
      simp only [Int.natCast_mul]; generalize (t.o : Int) = o; generalize (t.e : Int) = e; grind
    rw [e] at q
    simp only [lsum, formT]; rw [w]; omega
theorem formS_le (f f' : Nat → Nat) : ∀ L : List It, (∀ t, t ∈ L → Good b m t) → lsum (formS b m f f') L ≤ 12 * (ws L : Int)
  | [], _ => by show (0 : Int) ≤ 12 * 0; decide
  | t :: L, h => by
    have ih := formS_le f f' L fun a ha => h a (by simp [ha])
    have g := h t (by simp)
    have k0 := g.lY (part f' 0); have k1 := g.lY (part f' 1); have k2 := g.lY (part f' 2)
    have l0 := g.lX (part f 0); have l1 := g.lX (part f 1); have l2 := g.lX (part f 2)
    have w : ws (t :: L) = t.e * (t.o * t.o) + ws L := rfl
    have e : (t.e : Int) * (2 * (t.o : Int) * (2 * (t.o : Int))) = 4 * ((t.e * (t.o * t.o) : Nat) : Int) := by
      simp only [Int.natCast_mul]; generalize (t.o : Int) = o; generalize (t.e : Int) = e; grind
    have p1 := Int.mul_le_mul_of_nonneg_left (prod_le (x := vS b m t.X f 0 1) (y := vS b m t.Y f' 0 1) (b := 2 * (t.o : Int)) (by simp only [vS, tv]; omega) (by simp only [vS, tv]; omega) (by simp only [vS, tv]; omega) (by simp only [vS, tv]; omega)) (Int.natCast_nonneg t.e)
    have p2 := Int.mul_le_mul_of_nonneg_left (prod_le (x := vS b m t.X f 0 2) (y := vS b m t.Y f' 0 2) (b := 2 * (t.o : Int)) (by simp only [vS, tv]; omega) (by simp only [vS, tv]; omega) (by simp only [vS, tv]; omega) (by simp only [vS, tv]; omega)) (Int.natCast_nonneg t.e)
    have p3 := Int.mul_le_mul_of_nonneg_left (prod_le (x := vS b m t.X f 1 2) (y := vS b m t.Y f' 1 2) (b := 2 * (t.o : Int)) (by simp only [vS, tv]; omega) (by simp only [vS, tv]; omega) (by simp only [vS, tv]; omega) (by simp only [vS, tv]; omega)) (Int.natCast_nonneg t.e)
    rw [e] at p1 p2 p3
    simp only [lsum, formS]; rw [w]; omega
end BookCrossing.Weighted
