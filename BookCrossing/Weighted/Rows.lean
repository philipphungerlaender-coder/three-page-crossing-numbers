import BookCrossing.Weighted.Eval
/-! What the functions of the previous file compute, on subsets. -/
namespace BookCrossing.Weighted
open BookCrossing.Cyclic
open BookCrossing BookCrossing.Check
open BookCrossing.Num (W W_pos upd pack ones pack_add pack_smul pack_ones pack_const pack_congr okN okN_one Local K sumN sumN_congr sumN_add sumN_zero sumN_comm sumN_le sumN_const pack_sumN)

/-! ### Sums over lists -/
theorem sumI_eq (F : It → Nat) : ∀ L, sumI F L = sumG F L
  | [] => rfl
  | t :: L => by
    show F t + sumI F L = F t + sumG F L
    rw [sumI_eq F L]
theorem sumG_congr' {ι : Type} {F G : ι → Nat} : ∀ {L : List ι}, (∀ a, a ∈ L → F a = G a) → sumG F L = sumG G L
  | [], _ => rfl
  | a :: L, h => by simp only [sumG]; rw [h a (by simp), sumG_congr' fun b hb => h b (by simp [hb])]
theorem sumG_le {ι : Type} {F G : ι → Nat} : ∀ {L : List ι}, (∀ a, a ∈ L → F a ≤ G a) → sumG F L ≤ sumG G L
  | [], _ => Nat.le_refl _
  | a :: L, h => Nat.add_le_add (h a (by simp)) (sumG_le fun b hb => h b (by simp [hb]))
theorem dotL_eq (F G : It → Nat) : ∀ L : List It, dotL (L.map F) (L.map G) = sumG (fun t => G t * F t) L
  | [] => rfl
  | t :: L => by
    show G t * F t + dotL (L.map F) (L.map G) = _
    rw [dotL_eq F G L]; rfl
theorem dotL_cons (y x : Nat) (ys xs : List Nat) : dotL (y :: ys) (x :: xs) = x * y + dotL ys xs := rfl

theorem lo_eq (c : Nat) : ∀ xs, lo c xs = xs.map fun x => x % c
  | [] => rfl
  | x :: xs => by
    show x % c :: lo c xs = _
    rw [lo_eq c xs]; rfl
theorem hi_eq (c : Nat) : ∀ xs, hi c xs = xs.map fun x => x / c
  | [] => rfl
  | x :: xs => by
    show x / c :: hi c xs = _
    rw [hi_eq c xs]; rfl
theorem look_treeU {α : Type} (fin : List Nat → α) (b : Nat) (s : Nat → Bool) : ∀ (d : Nat) (xs : List Nat), look d (treeU fin b d xs) s = fin (xs.map fun x => res b d x s)
  | 0, xs => by
    show fin xs = fin (xs.map fun x => x)
    rw [List.map_id']
  | d + 1, xs => by
    show look d (bif s d then treeU fin b d (hi (cut b d) xs) else treeU fin b d (lo (cut b d) xs)) s = _
    cases hs : s d
    · show look d (treeU fin b d (lo (cut b d) xs)) s = _
      rw [look_treeU fin b s d, lo_eq, List.map_map]
      congr 1; apply List.map_congr_left; intro x _
      show res b d (x % 2 ^ (b * 2 ^ d)) s = bif s d then _ else _
      rw [hs]; rfl
    · show look d (treeU fin b d (hi (cut b d) xs)) s = _
      rw [look_treeU fin b s d, hi_eq, List.map_map]
      congr 1; apply List.map_congr_left; intro x _
      show res b d (x / 2 ^ (b * 2 ^ d)) s = bif s d then _ else _
      rw [hs]; rfl

/-! ### Crossings -/
theorem packS_sumN (b d : Nat) (F : Nat → (Nat → Bool) → Nat) : ∀ n, packS b d (fun s => sumN n fun i => F i s) = sumN n fun i => packS b d (F i)
  | 0 => by simp only [sumN]; rw [packS_const]; simp
  | n + 1 => by simp only [sumN]; rw [packS_add, packS_sumN b d F n]
theorem beq_nat (a b : Nat) : (a == b) = Nat.beq a b := by
  rw [Bool.eq_iff_iff, beq_iff_eq]; exact ⟨fun h => h ▸ Nat.beq_refl a, Nat.eq_of_beq_eq_true⟩
theorem indS_eq (b j : Nat) : ∀ k, j < k → indS b j k = packS b k fun s => bif s j then 1 else 0
  | 0, h => absurd h (Nat.not_lt_zero _)
  | k + 1, h => by
    show (bif Nat.beq j k then cut b k * onesS b k else indS b j k + cut b k * indS b j k) = _
    by_cases e : j = k
    · subst e
      rw [Nat.beq_refl j]
      simp only [packS]
      have h0 : ∀ v, updB (fun _ => v) j v j = v := by simp [updB]
      have h1 : ∀ s : Nat → Bool, (bif updB s j false j then 1 else 0 : Nat) = 0 := by intro s; simp [updB]
      have h2 : ∀ s : Nat → Bool, (bif updB s j true j then 1 else 0 : Nat) = 1 := by intro s; simp [updB]
      rw [packS_congr h1, packS_congr h2, packS_ones, packS_const, Nat.zero_mul, Nat.zero_add]; rfl
    · have hb : Nat.beq j k = false := by rw [← beq_nat]; simp [e]
      rw [hb]
      simp only [packS]
      have h1 : ∀ v, ∀ s : Nat → Bool, (bif updB s k v j then 1 else 0 : Nat) = bif s j then 1 else 0 := by intro v s; simp [updB, e]
      rw [packS_congr (h1 false), packS_congr (h1 true), ← indS_eq b j k (by omega)]; rfl
/-- crossings between the edges to `s` at the first vertex and those to `s'` at the second one -/
def cX (m d : Nat) (s s' : Nat → Bool) : Nat := sumN m fun i => bif s i then (sumN m fun j => bif X m d i j then (bif s' j then 1 else 0) else 0) else 0
theorem rowX_eq (b m d i : Nat) : ∀ n, n ≤ m → rowX b m d i n = packS b m fun s => sumN n fun j => bif X m d i j then (bif s j then 1 else 0) else 0
  | 0, _ => by simp only [sumN]; rw [packS_const]; simp [rowX]
  | n + 1, h => by
    simp only [sumN]
    rw [packS_add, ← rowX_eq b m d i n (by omega)]
    show rowX b m d i n + _ = _
    congr 1
    cases X m d i n
    · simp only [Bool.cond_false]; rw [packS_const]; simp
    · exact indS_eq b n m (by omega)
theorem crel_eq (m d : Nat) (f f' : Nat → Nat) (hf : ∀ i, i < m → f i < 3) :
    cX m d (part f 0) (part f' 0) + (cX m d (part f 1) (part f' 1) + cX m d (part f 2) (part f' 2)) = crel m d f f' := by
  simp only [cX, crel]
  rw [← sumN_add, ← sumN_add]
  apply sumN_congr
  intro i hi
  have key : ∀ q, f i = q → (sumN m fun j => bif X m d i j then (bif part f' q j then 1 else 0) else 0) = sumN m fun j => bif (f i == f' j) && X m d i j then 1 else 0 := by
    intro q hq
    apply sumN_congr
    intro j _
    rw [hq]
    show (bif X m d i j then (bif f' j == q then 1 else 0) else 0) = _
    rw [show (f' j == q) = (q == f' j) from BEq.comm]
    cases q == f' j <;> cases X m d i j <;> rfl
  show (bif f i == 0 then _ else 0) + ((bif f i == 1 then _ else 0) + (bif f i == 2 then _ else 0)) = _
  have h3 := hf i hi
  match hx : f i, h3 with
  | 0, _ => have := key 0 hx; rw [hx] at this; rw [← this]; exact Nat.add_zero _
  | 1, _ => have := key 1 hx; rw [hx] at this; rw [← this]; exact Nat.zero_add _
  | 2, _ => have := key 2 hx; rw [hx] at this; rw [← this]; exact (Nat.zero_add _).trans (Nat.zero_add _)
theorem cX_congr (m d : Nat) (s : Nat → Bool) {s1 s2 : Nat → Bool} (h : ∀ i, i < m → s1 i = s2 i) : cX m d s s1 = cX m d s s2 := by
  apply sumN_congr; intro i _
  have : (sumN m fun j => bif X m d i j then (bif s1 j then 1 else 0) else 0) = sumN m fun j => bif X m d i j then (bif s2 j then 1 else 0) else 0 := by
    apply sumN_congr; intro j hj; rw [h j hj]
  rw [this]
theorem cX_le (m d : Nat) (s s' : Nat → Bool) : cX m d s s' ≤ m * m := by
  apply sumN_le_const; intro i _
  have : (sumN m fun j => bif X m d i j then (bif s' j then 1 else 0) else 0) ≤ m := by
    have := sumN_le_const (n := m) (c := 1) (F := fun j => bif X m d i j then (bif s' j then 1 else 0) else 0) fun j _ => by
      cases X m d i j <;> cases s' j <;> decide
    omega
  cases s i
  · exact Nat.zero_le _
  · exact this

/-! ### Entries of the tables -/
/-- both tables of an item are small enough -/
structure Good (b m : Nat) (t : It) : Prop where
  hX : t.X < Z b m
  hY : t.Y < Z b m
  lX : ∀ s, fld b m t.X s < 2 * t.o
  lY : ∀ s, fld b m t.Y s < 2 * t.o

section
variable (b m : Nat) (LS LT : List It)
def dU (s s' : Nat → Bool) : Nat := sumG (fun t => fld b m t.X s * (t.e * fld b m t.Y s')) LS
def kp (s : Nat → Bool) : Nat := sumG (fun t => t.o * t.e * (2 * t.o - fld b m t.X s)) LT
def dW (s s' : Nat → Bool) : Nat := kp b m LT s + sumG (fun t => fld b m t.X s * (t.e * (2 * t.o - fld b m t.Y s'))) LT
def tt (s' : Nat → Bool) : Nat := sumG (fun t => 2 * t.o * t.e * fld b m t.Y s') LS
def sg (s' : Nat → Bool) : Nat := sumG (fun t => 4 * t.o * t.e * (2 * t.o - fld b m t.Y s')) LS + sumG (fun t => 3 * t.o * t.e * fld b m t.Y s') LT
def dA (s s' : Nat → Bool) : Nat := dU b m LS s s' + dW b m LT s s'
def dB (M d : Nat) (s s' : Nat → Bool) : Nat := M * cX m d s s' + (2 * (tt b m LS s' - dU b m LS s s') + dW b m LT s s')
end

variable {b m : Nat} {LS LT : List It}
theorem ws_eq (c : Nat) : ∀ L : List It, sumG (fun t => c * (t.e * (t.o * t.o))) L = c * ws L
  | [] => rfl
  | t :: L => by
    have w : ws (t :: L) = t.e * (t.o * t.o) + ws L := rfl
    simp only [sumG]; rw [ws_eq c L, w, Nat.mul_add]
theorem mul_le2 {x y o e : Nat} (hx : x ≤ 2 * o) (hy : y ≤ 2 * o) : x * (e * y) ≤ 4 * (e * (o * o)) := by
  have h1 := Nat.mul_le_mul hx (Nat.mul_le_mul_left e hy)
  have e1 : 2 * o * (e * (2 * o)) = 4 * (e * (o * o)) := by grind
  omega
theorem mul_le1 {y o e : Nat} (c : Nat) (hy : y ≤ 2 * o) : c * o * e * y ≤ 2 * c * (e * (o * o)) := by
  have h1 := Nat.mul_le_mul_left (c * o * e) hy
  have e1 : c * o * e * (2 * o) = 2 * c * (e * (o * o)) := by grind
  omega
theorem dU_le (h : ∀ t, t ∈ LS → Good b m t) (s s' : Nat → Bool) : dU b m LS s s' ≤ 4 * ws LS := by
  rw [← ws_eq]
  exact sumG_le fun t ht => mul_le2 (Nat.le_of_lt ((h t ht).lX s)) (Nat.le_of_lt ((h t ht).lY s'))
theorem kp_le (s : Nat → Bool) : kp b m LT s ≤ 2 * ws LT := by
  rw [← ws_eq]
  refine sumG_le fun t _ => ?_
  have := mul_le1 (y := 2 * t.o - fld b m t.X s) (o := t.o) (e := t.e) 1 (Nat.sub_le _ _)
  simpa using this
theorem dW_le (h : ∀ t, t ∈ LT → Good b m t) (s s' : Nat → Bool) : dW b m LT s s' ≤ 6 * ws LT := by
  have h1 := kp_le (b := b) (m := m) (LT := LT) s
  have h2 : sumG (fun t => fld b m t.X s * (t.e * (2 * t.o - fld b m t.Y s'))) LT ≤ 4 * ws LT := by
    rw [← ws_eq]
    exact sumG_le fun t ht => mul_le2 (Nat.le_of_lt ((h t ht).lX s)) (Nat.sub_le _ _)
  unfold dW; omega
theorem tt_le (h : ∀ t, t ∈ LS → Good b m t) (s' : Nat → Bool) : tt b m LS s' ≤ 4 * ws LS := by
  rw [← ws_eq]
  exact sumG_le fun t ht => mul_le1 2 (Nat.le_of_lt ((h t ht).lY s'))
theorem dU_le_tt (h : ∀ t, t ∈ LS → Good b m t) (s s' : Nat → Bool) : dU b m LS s s' ≤ tt b m LS s' := by
  refine sumG_le fun t ht => ?_
  have h1 := Nat.mul_le_mul_right (t.e * fld b m t.Y s') (Nat.le_of_lt ((h t ht).lX s))
  have e1 : 2 * t.o * (t.e * fld b m t.Y s') = 2 * t.o * t.e * fld b m t.Y s' := by grind
  omega
theorem sg_le (hT : ∀ t, t ∈ LT → Good b m t) (s' : Nat → Bool) : sg b m LS LT s' ≤ 8 * ws LS + 6 * ws LT := by
  rw [← ws_eq, ← ws_eq]
  exact Nat.add_le_add (sumG_le fun t _ => mul_le1 4 (Nat.sub_le _ _)) (sumG_le fun t ht => mul_le1 3 (Nat.le_of_lt ((hT t ht).lY s')))

/-! ### Dependence on the elements below `m` -/
theorem locS_sumG (F : It → (Nat → Bool) → Nat) (h : ∀ t, LocS m (F t)) : ∀ L, LocS m fun s => sumG (fun t => F t s) L
  | [], _, _, _ => rfl
  | t :: L, s, s', e => by
    have ih : sumG (fun t => F t s) L = sumG (fun t => F t s') L := locS_sumG F h L s s' e
    show F t s + sumG (fun t => F t s) L = F t s' + sumG (fun t => F t s') L
    rw [h t s s' e, ih]
theorem locS_fY (F : It → Nat → Nat) : LocS m fun s => sumG (fun t => F t (fld b m t.Y s)) LS :=
  locS_sumG (fun t s => F t (fld b m t.Y s)) (fun t s s' e => by show F t _ = F t _; rw [fld_congr b m t.Y s s' e]) LS
theorem locS_fX (F : It → Nat → Nat) : LocS m fun s => sumG (fun t => F t (fld b m t.X s)) LS :=
  locS_sumG (fun t s => F t (fld b m t.X s)) (fun t s s' e => by show F t _ = F t _; rw [fld_congr b m t.X s s' e]) LS
theorem locS_dU (s : Nat → Bool) : LocS m (dU b m LS s) := locS_fY fun t y => fld b m t.X s * (t.e * y)
theorem locS_kp : LocS m (kp b m LT) := locS_fX fun t x => t.o * t.e * (2 * t.o - x)
theorem locS_dW (s : Nat → Bool) : LocS m (dW b m LT s) := fun s1 s2 e => by
  have := locS_fY (b := b) (m := m) (LS := LT) (fun t y => fld b m t.X s * (t.e * (2 * t.o - y))) s1 s2 e
  show kp b m LT s + _ = kp b m LT s + _
  exact congrArg _ this
theorem locS_tt : LocS m (tt b m LS) := locS_fY fun t y => 2 * t.o * t.e * y
theorem locS_sg : LocS m (sg b m LS LT) := fun s1 s2 e => by
  have h1 : sumG (fun t => 4 * t.o * t.e * (2 * t.o - fld b m t.Y s1)) LS = sumG (fun t => 4 * t.o * t.e * (2 * t.o - fld b m t.Y s2)) LS :=
    locS_fY (fun t y => 4 * t.o * t.e * (2 * t.o - y)) s1 s2 e
  have h2 : sumG (fun t => 3 * t.o * t.e * fld b m t.Y s1) LT = sumG (fun t => 3 * t.o * t.e * fld b m t.Y s2) LT :=
    locS_fY (fun t y => 3 * t.o * t.e * y) s1 s2 e
  unfold sg; rw [h1, h2]
theorem locS_dA (s : Nat → Bool) : LocS m (dA b m LS LT s) := fun s1 s2 e => by unfold dA; rw [locS_dU s s1 s2 e, locS_dW s s1 s2 e]
theorem locS_dB (M d : Nat) (s : Nat → Bool) : LocS m (dB b m LS LT M d s) := fun s1 s2 e => by
  unfold dB; rw [locS_dU s s1 s2 e, locS_dW s s1 s2 e, locS_tt s1 s2 e, cX_congr m d s e]

/-! ### The tables are packed numbers -/
theorem co_eq {o y : Nat} (hy : y < Z b m) (l : ∀ s, fld b m y s < 2 * o) : 2 * o * onesS b m - y = packS b m fun s => 2 * o - fld b m y s := by
  rw [packS_sub b m (fun _ => 2 * o) (fld b m y) fun s => Nat.le_of_lt (l s), packS_const, packS_fld b m y hy]
theorem tabS_eq (h : ∀ t, t ∈ LS → Good b m t) (s : Nat → Bool) :
    look m (treeU (dotL (LS.map fun t => Nat.mul t.e t.Y)) b m (LS.map It.X)) s = packS b m (dU b m LS s) := by
  rw [look_treeU, List.map_map, dotL_eq]
  unfold dU
  rw [packS_sumG]
  apply sumG_congr'; intro t ht
  show res b m t.X s * (t.e * t.Y) = _
  rw [packS_smul, packS_smul, packS_fld b m t.Y (h t ht).hY, res_eq b m t.X s (h t ht).hX]
theorem kap_eq (h : ∀ t, t ∈ LT → Good b m t) : sumI (fun t => Nat.mul (Nat.mul t.o t.e) (Nat.sub (Nat.mul (Nat.mul 2 t.o) (onesS b m)) t.X)) LT = packS b m (kp b m LT) := by
  rw [sumI_eq]
  unfold kp
  rw [packS_sumG]
  apply sumG_congr'; intro t ht
  show t.o * t.e * (2 * t.o * onesS b m - t.X) = _
  rw [packS_smul, co_eq (h t ht).hX (h t ht).lX]
theorem tabT_eq (h : ∀ t, t ∈ LT → Good b m t) (hb : 2 * ws LT < 2 ^ b) (s : Nat → Bool) :
    look m (treeU (dotL (onesS b m :: LT.map fun t => Nat.mul t.e (Nat.sub (Nat.mul (Nat.mul 2 t.o) (onesS b m)) t.Y))) b m
      (packS b m (kp b m LT) :: LT.map It.X)) s = packS b m (dW b m LT s) := by
  have h0 : ∀ s, kp b m LT s < 2 ^ b := fun s => Nat.lt_of_le_of_lt (kp_le s) hb
  rw [look_treeU, List.map_cons, List.map_map, dotL_cons, dotL_eq, res_eq b m _ s (packS_lt b m _ h0), fld_packS b m _ h0 locS_kp]
  unfold dW
  rw [packS_add, packS_const, packS_sumG]
  congr 1
  apply sumG_congr'; intro t ht
  show res b m t.X s * (t.e * (2 * t.o * onesS b m - t.Y)) = _
  rw [packS_smul, packS_smul, co_eq (h t ht).hY (h t ht).lY, res_eq b m t.X s (h t ht).hX]
theorem tot_eq (h : ∀ t, t ∈ LS → Good b m t) : sumI (fun t => Nat.mul (Nat.mul (Nat.mul 2 t.o) t.e) t.Y) LS = packS b m (tt b m LS) := by
  rw [sumI_eq]
  unfold tt
  rw [packS_sumG]
  apply sumG_congr'; intro t ht
  show 2 * t.o * t.e * t.Y = _
  rw [packS_smul, packS_fld b m t.Y (h t ht).hY]
theorem stS_eq (hS : ∀ t, t ∈ LS → Good b m t) (hT : ∀ t, t ∈ LT → Good b m t) :
    Nat.add (sumI (fun t => Nat.mul (Nat.mul (Nat.mul 4 t.o) t.e) (Nat.sub (Nat.mul (Nat.mul 2 t.o) (onesS b m)) t.Y)) LS) (sumI (fun t => Nat.mul (Nat.mul (Nat.mul 3 t.o) t.e) t.Y) LT)
      = packS b m (sg b m LS LT) := by
  rw [sumI_eq, sumI_eq]
  unfold sg
  rw [packS_add, packS_sumG, packS_sumG]
  show Nat.add _ _ = Nat.add _ _
  congr 1
  · apply sumG_congr'; intro t ht
    show 4 * t.o * t.e * (2 * t.o * onesS b m - t.Y) = _
    rw [packS_smul, co_eq (hS t ht).hY (hS t ht).lY]
  · apply sumG_congr'; intro t ht
    show 3 * t.o * t.e * t.Y = _
    rw [packS_smul, packS_fld b m t.Y (hT t ht).hY]
theorem tabX_eq (M d : Nat) (s : Nat → Bool) : look m (addR (fun i => Nat.mul M (rowX b m d i m)) m 0) s = packS b m fun s' => M * cX m d s s' := by
  rw [look_addR, Nat.zero_add, packS_smul]
  unfold cX
  rw [packS_sumN, ← BookCrossing.Num.sumN_mul]
  apply sumN_congr; intro i _
  cases s i
  · simp only [Bool.cond_false]; rw [packS_const]; simp
  · simp only [Bool.cond_true]
    show M * rowX b m d i m = _
    rw [rowX_eq b m d i m (Nat.le_refl _)]
end BookCrossing.Weighted
