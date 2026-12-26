import BookCrossing.Check.Sound
/-! Large natural numbers whose digits in base `2 ^ b` are the values of a function on all subsets of `{0, …, d - 1}`. -/
namespace BookCrossing.Cyclic
open BookCrossing BookCrossing.Check
open BookCrossing.Num (split_mod split_div pack pack_congr W W_pos upd)

def updB (s : Nat → Bool) (d : Nat) (v : Bool) : Nat → Bool := fun i => if i = d then v else s i
/-- weight of the upper half -/
def Z (b d : Nat) : Nat := 2 ^ (b * 2 ^ d)
theorem Z_pos (b d : Nat) : 0 < Z b d := Nat.pow_pos (by decide)
theorem Z_succ (b d : Nat) : Z b (d + 1) = Z b d * Z b d := by
  unfold Z; rw [← Nat.pow_add]; congr 1; rw [Nat.pow_succ]; grind

/-- the number with digits `F s` -/
def packS (b : Nat) : (d : Nat) → ((Nat → Bool) → Nat) → Nat
  | 0, F => F fun _ => false
  | d + 1, F => packS b d (fun s => F (updB s d false)) + Z b d * packS b d fun s => F (updB s d true)
def onesS (b : Nat) : Nat → Nat
  | 0 => 1
  | d + 1 => onesS b d + Z b d * onesS b d

theorem packS_congr {b d : Nat} {F G : (Nat → Bool) → Nat} (h : ∀ s, F s = G s) : packS b d F = packS b d G := by
  have : F = G := funext h
  rw [this]
theorem packS_add (b : Nat) : ∀ (d : Nat) (F G : (Nat → Bool) → Nat), packS b d (fun s => F s + G s) = packS b d F + packS b d G
  | 0, _, _ => rfl
  | d + 1, F, G => by
    simp only [packS, packS_add b d]
    generalize Z b d = w
    grind
theorem packS_smul (b c : Nat) : ∀ (d : Nat) (F : (Nat → Bool) → Nat), packS b d (fun s => c * F s) = c * packS b d F
  | 0, _ => rfl
  | d + 1, F => by
    simp only [packS, packS_smul b c d]
    generalize Z b d = w
    grind
theorem packS_ones (b : Nat) : ∀ d : Nat, packS b d (fun _ => 1) = onesS b d
  | 0 => rfl
  | d + 1 => by simp only [packS, packS_ones b d, onesS]
theorem packS_const (b c d : Nat) : packS b d (fun _ => c) = c * onesS b d := by
  have h := packS_smul b c d (fun _ => 1)
  rw [packS_ones] at h
  simpa using h
theorem packS_sub (b d : Nat) (F G : (Nat → Bool) → Nat) (h : ∀ s, G s ≤ F s) : packS b d (fun s => F s - G s) = packS b d F - packS b d G := by
  have e : packS b d F = packS b d (fun s => F s - G s) + packS b d G := by
    rw [← packS_add]; exact packS_congr fun s => by have := h s; omega
  omega
theorem packS_sumG {ι : Type} (b d : Nat) (F : ι → (Nat → Bool) → Nat) : ∀ L, packS b d (fun s => sumG (fun φ => F φ s) L) = sumG (fun φ => packS b d (F φ)) L
  | [] => by simp only [sumG]; rw [packS_const]; simp
  | φ :: L => by simp only [sumG]; rw [packS_add, packS_sumG b d F L]

theorem packS_lt (b : Nat) : ∀ (d : Nat) (F : (Nat → Bool) → Nat), (∀ s, F s < 2 ^ b) → packS b d F < Z b d
  | 0, F, h => by
    show F _ < 2 ^ (b * 2 ^ 0)
    simpa using h fun _ => false
  | d + 1, F, h => by
    have h1 := packS_lt b d (fun s => F (updB s d false)) fun s => h _
    have h2 := packS_lt b d (fun s => F (updB s d true)) fun s => h _
    rw [Z_succ]
    show packS b d (fun s => F (updB s d false)) + Z b d * packS b d (fun s => F (updB s d true)) < _
    generalize packS b d (fun s => F (updB s d false)) = x at *
    generalize packS b d (fun s => F (updB s d true)) = y at *
    generalize Z b d = w at *
    calc x + w * y < w + w * y := by omega
      _ = w * (y + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      _ ≤ w * w := Nat.mul_le_mul_left _ h2

/-- a function that only depends on the elements below `d` -/
def LocS (d : Nat) (F : (Nat → Bool) → Nat) : Prop := ∀ s s' : Nat → Bool, (∀ i, i < d → s i = s' i) → F s = F s'
theorem locS_upd {d : Nat} {F : (Nat → Bool) → Nat} (h : LocS (d + 1) F) (v : Bool) : LocS d fun s => F (updB s d v) := by
  intro s s' hs
  apply h
  intro i hi
  by_cases e : i = d
  · simp [updB, e]
  · simp [updB, e]; exact hs i (by omega)

theorem fld_packS (b : Nat) : ∀ (d : Nat) (F : (Nat → Bool) → Nat), (∀ s, F s < 2 ^ b) → LocS d F → ∀ s, fld b d (packS b d F) s = F s
  | 0, F, h, l, s => by
    show F (fun _ => false) % 2 ^ b = F s
    rw [Nat.mod_eq_of_lt (h _)]; exact l _ _ fun i hi => absurd hi (Nat.not_lt_zero i)
  | d + 1, F, h, l, s => by
    have h1 := packS_lt b d (fun s => F (updB s d false)) fun s => h _
    have key : ∀ v, s d = v → F s = F (updB s d v) := by
      intro v hv
      apply l; intro i _
      by_cases e : i = d
      · simp [updB, e, hv]
      · simp [updB, e]
    show (bif s d then fld b d ((packS b d (fun s => F (updB s d false)) + Z b d * packS b d fun s => F (updB s d true)) / Z b d) s
      else fld b d ((packS b d (fun s => F (updB s d false)) + Z b d * packS b d fun s => F (updB s d true)) % Z b d) s) = F s
    rw [split_div h1, split_mod h1]
    cases hs : s d
    · rw [key _ hs]; exact fld_packS b d (fun s => F (updB s d false)) (fun s => h _) (locS_upd l false) s
    · rw [key _ hs]; exact fld_packS b d (fun s => F (updB s d true)) (fun s => h _) (locS_upd l true) s

theorem locS_fld (b d x : Nat) : LocS d (fld b d x) := fun s s' h => fld_congr b d x s s' h
theorem fld_upd2 (b d x : Nat) (s : Nat → Bool) (v : Bool) : fld b (d + 1) x (updB s d v) = bif v then fld b d (x / Z b d) s else fld b d (x % Z b d) s := by
  show (bif updB s d v d then _ else _) = _
  have h : updB s d v d = v := by simp [updB]
  rw [h]
  cases v <;> exact fld_congr b d _ _ _ fun i hi => by simp [updB, Nat.ne_of_lt hi]
/-- every small number is the packed number of its fields -/
theorem packS_fld (b : Nat) : ∀ (d x : Nat), x < Z b d → packS b d (fld b d x) = x
  | 0, x, h => by
    show x % 2 ^ b = x
    apply Nat.mod_eq_of_lt
    have : Z b 0 = 2 ^ b := by unfold Z; simp
    rw [this] at h; exact h
  | d + 1, x, h => by
    show packS b d (fun s => fld b (d + 1) x (updB s d false)) + Z b d * packS b d (fun s => fld b (d + 1) x (updB s d true)) = x
    rw [packS_congr fun s => fld_upd2 b d x s false, packS_congr fun s => fld_upd2 b d x s true]
    show packS b d (fld b d (x % Z b d)) + Z b d * packS b d (fld b d (x / Z b d)) = x
    rw [Z_succ] at h
    rw [packS_fld b d _ (Nat.mod_lt _ (Z_pos b d)), packS_fld b d _ (Nat.div_lt_of_lt_mul h)]
    exact Nat.mod_add_div _ _

theorem res_eq (b : Nat) : ∀ (d x : Nat) (s : Nat → Bool), x < Z b d → res b d x s = fld b d x s
  | 0, x, s, h => by
    have : Z b 0 = 2 ^ b := by unfold Z; simp
    rw [this] at h; exact (Nat.mod_eq_of_lt h).symm
  | d + 1, x, s, h => by
    show (bif s d then res b d (x / Z b d) s else res b d (x % Z b d) s) = bif s d then fld b d (x / Z b d) s else fld b d (x % Z b d) s
    rw [Z_succ] at h
    rw [res_eq b d _ s (Nat.mod_lt _ (Z_pos b d)), res_eq b d _ s (Nat.div_lt_of_lt_mul h)]

/-! ### Expansion to partitions -/
/-- shift that belongs to the factor `W b d` -/
def sh (b d : Nat) : Nat := Nat.mul b (Nat.pow 3 d)
theorem shl_eq (b d x : Nat) : Nat.shiftLeft x (sh b d) = W b d * x := by
  show x <<< (b * 3 ^ d) = 2 ^ (b * 3 ^ d) * x
  rw [Nat.shiftLeft_eq, Nat.mul_comm]

/-- expansion of a packed table over subsets to partitions; the subset is the part `0`, `1` or `2` -/
noncomputable def xp0 (b d : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun x => x) (fun d ih x =>
    Nat.add (ih (Nat.div x (cut b d))) (Nat.shiftLeft (Nat.add (ih (Nat.mod x (cut b d))) (Nat.shiftLeft (ih (Nat.mod x (cut b d))) (sh b d))) (sh b d))) d
noncomputable def xp1 (b d : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun x => x) (fun d ih x =>
    Nat.add (ih (Nat.mod x (cut b d))) (Nat.shiftLeft (Nat.add (ih (Nat.div x (cut b d))) (Nat.shiftLeft (ih (Nat.mod x (cut b d))) (sh b d))) (sh b d))) d
noncomputable def xp2 (b d : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun x => x) (fun d ih x =>
    Nat.add (ih (Nat.mod x (cut b d))) (Nat.shiftLeft (Nat.add (ih (Nat.mod x (cut b d))) (Nat.shiftLeft (ih (Nat.div x (cut b d))) (sh b d))) (sh b d))) d
noncomputable def xp (b d q : Nat) (x : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) (xp0 b d x) (fun q' _ => Nat.rec (motive := fun _ => Nat) (xp1 b d x) (fun _ _ => xp2 b d x) q') q

theorem part_upd (f : Nat → Nat) (d y q : Nat) : part (upd f d y) q = updB (part f q) d (y == q) := by
  funext i
  by_cases e : i = d
  · simp [part, upd, updB, e]
  · simp [part, upd, updB, e]
theorem cut_eq (b d : Nat) : cut b d = Z b d := rfl

theorem xp0_packS (b : Nat) : ∀ (d : Nat) (F : (Nat → Bool) → Nat), (∀ s, F s < 2 ^ b) → LocS d F → xp0 b d (packS b d F) = pack b d fun f => F (part f 0)
  | 0, F, _, l => l _ _ fun i hi => absurd hi (Nat.not_lt_zero i)
  | d + 1, F, h, l => by
    have h1 := packS_lt b d (fun s => F (updB s d false)) fun s => h _
    show Nat.add (xp0 b d ((packS b d (fun s => F (updB s d false)) + Z b d * packS b d fun s => F (updB s d true)) / Z b d))
      (Nat.shiftLeft (Nat.add (xp0 b d ((packS b d (fun s => F (updB s d false)) + Z b d * packS b d fun s => F (updB s d true)) % Z b d))
        (Nat.shiftLeft (xp0 b d ((packS b d (fun s => F (updB s d false)) + Z b d * packS b d fun s => F (updB s d true)) % Z b d)) (sh b d))) (sh b d)) = _
    rw [split_div h1, split_mod h1, xp0_packS b d _ (fun s => h _) (locS_upd l _), xp0_packS b d _ (fun s => h _) (locS_upd l _), shl_eq, shl_eq]
    simp only [pack, part_upd]; rfl
theorem xp1_packS (b : Nat) : ∀ (d : Nat) (F : (Nat → Bool) → Nat), (∀ s, F s < 2 ^ b) → LocS d F → xp1 b d (packS b d F) = pack b d fun f => F (part f 1)
  | 0, F, _, l => l _ _ fun i hi => absurd hi (Nat.not_lt_zero i)
  | d + 1, F, h, l => by
    have h1 := packS_lt b d (fun s => F (updB s d false)) fun s => h _
    show Nat.add (xp1 b d ((packS b d (fun s => F (updB s d false)) + Z b d * packS b d fun s => F (updB s d true)) % Z b d))
      (Nat.shiftLeft (Nat.add (xp1 b d ((packS b d (fun s => F (updB s d false)) + Z b d * packS b d fun s => F (updB s d true)) / Z b d))
        (Nat.shiftLeft (xp1 b d ((packS b d (fun s => F (updB s d false)) + Z b d * packS b d fun s => F (updB s d true)) % Z b d)) (sh b d))) (sh b d)) = _
    rw [split_div h1, split_mod h1, xp1_packS b d _ (fun s => h _) (locS_upd l _), xp1_packS b d _ (fun s => h _) (locS_upd l _), shl_eq, shl_eq]
    simp only [pack, part_upd]; rfl
theorem xp2_packS (b : Nat) : ∀ (d : Nat) (F : (Nat → Bool) → Nat), (∀ s, F s < 2 ^ b) → LocS d F → xp2 b d (packS b d F) = pack b d fun f => F (part f 2)
  | 0, F, _, l => l _ _ fun i hi => absurd hi (Nat.not_lt_zero i)
  | d + 1, F, h, l => by
    have h1 := packS_lt b d (fun s => F (updB s d false)) fun s => h _
    show Nat.add (xp2 b d ((packS b d (fun s => F (updB s d false)) + Z b d * packS b d fun s => F (updB s d true)) % Z b d))
      (Nat.shiftLeft (Nat.add (xp2 b d ((packS b d (fun s => F (updB s d false)) + Z b d * packS b d fun s => F (updB s d true)) % Z b d))
        (Nat.shiftLeft (xp2 b d ((packS b d (fun s => F (updB s d false)) + Z b d * packS b d fun s => F (updB s d true)) / Z b d)) (sh b d))) (sh b d)) = _
    rw [split_div h1, split_mod h1, xp2_packS b d _ (fun s => h _) (locS_upd l _), xp2_packS b d _ (fun s => h _) (locS_upd l _), shl_eq, shl_eq]
    simp only [pack, part_upd]; rfl
theorem xp_packS (b d : Nat) (F : (Nat → Bool) → Nat) (h : ∀ s, F s < 2 ^ b) (l : LocS d F) : ∀ q, q < 3 → xp b d q (packS b d F) = pack b d fun f => F (part f q)
  | 0, _ => xp0_packS b d F h l
  | 1, _ => xp1_packS b d F h l
  | 2, _ => xp2_packS b d F h l
end BookCrossing.Cyclic

