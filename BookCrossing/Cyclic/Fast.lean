import BookCrossing.Cyclic.Local
/-! Fast evaluation of the checks for lists of types: crossings are looked up in tables over the subsets of the a-vertices, and only natural numbers are used. -/
namespace BookCrossing.Cyclic
open BookCrossing BookCrossing.Check
open BookCrossing.Num (sumN sumN_congr sumN_add)

/-! ### Fields that belong to a subset -/
/-- index of the set of edges on page `q`: `∑ 2 ^ i` over all `i < n` with `f i = q` -/
noncomputable def mask (f : Nat → Nat) (q : Nat) (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun i ih => bif Nat.beq (f i) q then Nat.add ih (Nat.pow 2 i) else ih) n
/-- entry of a packed table at the subset with a given index -/
def ent (b x k : Nat) : Nat := Nat.mod (Nat.div x (Nat.pow 2 (Nat.mul b k))) (Nat.pow 2 b)
theorem mask_lt (f : Nat → Nat) (q : Nat) : ∀ n, mask f q n < 2 ^ n
  | 0 => by show 0 < 1; decide
  | n + 1 => by
    have h := mask_lt f q n
    show (bif Nat.beq (f n) q then mask f q n + 2 ^ n else mask f q n) < 2 ^ (n + 1)
    rw [Nat.pow_succ]
    cases Nat.beq (f n) q
    · show mask f q n < _; omega
    · show mask f q n + 2 ^ n < _; omega
theorem ent_eq (b : Nat) (f : Nat → Nat) (q : Nat) : ∀ (n x : Nat), ent b x (mask f q n) = fld b n x (part f q)
  | 0, x => by
    show x / 2 ^ (b * 0) % 2 ^ b = x % 2 ^ b
    rw [Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  | n + 1, x => by
    show ent b x (bif Nat.beq (f n) q then mask f q n + 2 ^ n else mask f q n) = bif f n == q then fld b n (x / 2 ^ (b * 2 ^ n)) (part f q) else fld b n (x % 2 ^ (b * 2 ^ n)) (part f q)
    rw [beq_nat]
    have hl := mask_lt f q n
    cases Nat.beq (f n) q
    · show ent b x (mask f q n) = fld b n (x % 2 ^ (b * 2 ^ n)) (part f q)
      rw [← ent_eq b f q n]
      show x / 2 ^ (b * mask f q n) % 2 ^ b = x % 2 ^ (b * 2 ^ n) / 2 ^ (b * mask f q n) % 2 ^ b
      obtain ⟨k, hk⟩ : ∃ k, 2 ^ n = mask f q n + 1 + k := ⟨2 ^ n - mask f q n - 1, by omega⟩
      have e : 2 ^ (b * 2 ^ n) = 2 ^ (b * mask f q n) * (2 ^ b * 2 ^ (b * k)) := by
        rw [← Nat.pow_add, ← Nat.pow_add, hk]; congr 1; grind
      rw [e, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]
    · show ent b x (mask f q n + 2 ^ n) = fld b n (x / 2 ^ (b * 2 ^ n)) (part f q)
      rw [← ent_eq b f q n]
      show x / 2 ^ (b * (mask f q n + 2 ^ n)) % 2 ^ b = x / 2 ^ (b * 2 ^ n) / 2 ^ (b * mask f q n) % 2 ^ b
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.mul_add, Nat.add_comm (b * mask f q n)]

/-! ### Crossings -/
/-- crossings of the edges of `f` on page `q` with every set of edges at the distance `d`, packed with 7 bits -/
noncomputable def crow (m d : Nat) (f : Nat → Nat) (q n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun i ih => bif Nat.beq (f i) q then Nat.add ih (rowX 7 m d i m) else ih) n
theorem crow_eq (m d : Nat) (f : Nat → Nat) (q : Nat) : ∀ n, crow m d f q n = packS 7 m fun s => sumN n fun i => bif part f q i then (sumN m fun j => bif X m d i j then (bif s j then 1 else 0) else 0) else 0
  | 0 => by simp only [sumN]; rw [packS_const, Nat.zero_mul]; rfl
  | n + 1 => by
    simp only [sumN]
    rw [packS_add, ← crow_eq m d f q n]
    show (bif Nat.beq (f n) q then crow m d f q n + rowX 7 m d n m else crow m d f q n) = _
    unfold part
    rw [beq_nat]
    cases Nat.beq (f n) q
    · simp only [Bool.cond_false]; rw [packS_const]; simp
    · simp only [Bool.cond_true]; rw [rowX_eq 7 m d n m (Nat.le_refl _)]
/-- number of crossings, from the tables -/
noncomputable def crF (m d : Nat) (f f' : Nat → Nat) : Nat :=
  Nat.add (ent 7 (crow m d f 0 m) (mask f' 0 m)) (Nat.add (ent 7 (crow m d f 1 m) (mask f' 1 m)) (ent 7 (crow m d f 2 m) (mask f' 2 m)))
theorem crF_eq {m : Nat} (hm : m * m < 128) (d : Nat) (f f' : Nat → Nat) (hf : ∀ i, i < m → f i < 3) : crF m d f f' = crel m d f f' := by
  have key : ∀ q, ent 7 (crow m d f q m) (mask f' q m) = cX m d (part f q) (part f' q) := by
    intro q
    rw [ent_eq, crow_eq]
    exact fld_packS 7 m _ (fun s => Nat.lt_of_le_of_lt (cX_le m d (part f q) s) hm) (fun s s' h => cX_congr m d (part f q) h) _
  rw [← crel_eq m d f f' hf, ← key, ← key, ← key]; rfl

/-! ### Lists -/
/-- `∑ g x y` over three lists, with a second list that already contains the weights -/
noncomputable def dotN (X : List Nat) : List Nat → Nat :=
  List.rec (motive := fun _ => List Nat → Nat) (fun _ => 0) (fun x _ ih Y => List.rec (motive := fun _ => Nat) 0 (fun y Y' _ => Nat.add (Nat.mul x y) (ih Y')) Y) X
/-- `g x` for two lists -/
noncomputable def scale (G : List Nat) : List Nat → List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun _ => []) (fun g _ ih X => List.rec (motive := fun _ => List Nat) [] (fun x X' _ => Nat.mul g x :: ih X') X) G
def sumL : List Nat → Nat
  | [] => 0
  | x :: X => Nat.add x (sumL X)
/-- shifted values as integers -/
def low (o : Nat) (X : List Nat) : List Int := X.map fun (x : Nat) => (x : Int) - o
theorem dot_low (o : Nat) : ∀ G X Y : List Nat, X.length = G.length → Y.length = G.length →
    dot G (low o X) (low o Y) = (dotN (scale G X) Y : Int) - o * (sumL (scale G X) : Int) - o * (sumL (scale G Y) : Int) + o * o * (sumL G : Int)
  | [], [], [], _, _ => by simp [dot, dotN, scale, sumL]
  | g :: G, x :: X, y :: Y, h1, h2 => by
    have ih := dot_low o G X Y (by simpa using h1) (by simpa using h2)
    show (g : Int) * (((x : Int) - o) * ((y : Int) - o)) + dot G (low o X) (low o Y) = ((g * x * y + dotN (scale G X) Y : Nat) : Int) - o * ((g * x + sumL (scale G X) : Nat) : Int) - o * ((g * y + sumL (scale G Y) : Nat) : Int) + o * o * ((g + sumL G : Nat) : Int)
    rw [ih]
    simp only [Int.natCast_add, Int.natCast_mul]
    generalize (dotN (scale G X) Y : Int) = a; generalize (sumL (scale G X) : Int) = b; generalize (sumL (scale G Y) : Int) = c; generalize (sumL G : Int) = e
    grind
/-- shifted values as natural numbers -/
noncomputable def nat (o : Nat) (v : List Int) : List Nat := List.rec (motive := fun _ => List Nat) [] (fun z _ ih => Int.toNat (z + o) :: ih) v
theorem length_nat (o : Nat) : ∀ v, (nat o v).length = v.length
  | [] => rfl
  | z :: v => by show (nat o v).length + 1 = v.length + 1; rw [length_nat o v]
theorem low_nat (o : Nat) : ∀ v : List Int, (∀ z, z ∈ v → 0 ≤ z + o) → low o (nat o v) = v
  | [], _ => rfl
  | z :: v, h => by
    show (((Int.toNat (z + o) : Nat) : Int) - o) :: low o (nat o v) = z :: v
    rw [low_nat o v fun z hz => h z (by simp [hz]), Int.toNat_of_nonneg (h z (by simp))]; congr 1; omega

/-- a test for all pairs of a list, every unordered pair once -/
theorem allP_sound' {ι : Type} (p : ι → ι → Bool) (R : ι → ι → Prop) (h1 : ∀ a b, p a b = true → R a b) (h2 : ∀ a b, R a b → R b a) : ∀ L : List ι, allP p L = true → ∀ a, a ∈ L → ∀ b, b ∈ L → R a b
  | [], _, _, ha, _, _ => by simp at ha
  | c :: L, h, a, ha, b, hb => by
    have row : ∀ M : List ι, (List.rec (motive := fun _ => Bool) true (fun b _ ih' => and (p c b) ih') M : Bool) = true → ∀ b, b ∈ M → R c b := by
      intro M
      induction M with
      | nil => intro _ b hb; simp at hb
      | cons x M ih =>
        intro h b hb
        have h' : (p c x && (List.rec (motive := fun _ => Bool) true (fun b _ ih' => and (p c b) ih') M : Bool)) = true := h
        rw [Bool.and_eq_true] at h'
        rcases List.mem_cons.mp hb with e | e
        · rw [e]; exact h1 _ _ h'.1
        · exact ih h'.2 b e
    have h' : (p c c && ((List.rec (motive := fun _ => Bool) true (fun b _ ih' => and (p c b) ih') L : Bool) && allP p L)) = true := h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h'
    rcases List.mem_cons.mp ha with e | e <;> rcases List.mem_cons.mp hb with e' | e'
    · rw [e, e']; exact h1 _ _ h'.1
    · rw [e]; exact row L h'.2.1 b e'
    · rw [e']; exact h2 _ _ (row L h'.2.1 a e)
    · exact allP_sound' p R h1 h2 L h'.2.2 a e b e'

/-- crossings of two types whose gaps have the distance `d` -/
noncomputable def crD (m d : Nat) (f f' : Nat → Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) (Nat.min (crF m 0 f f') (crF m 0 f' f)) (fun k _ => crF m (Nat.succ k) f f') d
theorem crD_eq {m : Nat} (hm : m * m < 128) {d d' : Nat} (h : d ≤ d') (f f' : Nat → Nat) (hf : ∀ i, i < m → f i < 3) (hf' : ∀ i, i < m → f' i < 3) :
    crD m (d' - d) f f' = crT m d f d' f' := by
  unfold crT
  rcases Nat.lt_or_eq_of_le h with h | h
  · rw [ite_eq_left h]
    obtain ⟨k, hk⟩ : ∃ k, d' - d = k + 1 := ⟨d' - d - 1, by omega⟩
    rw [hk]; exact crF_eq hm (k + 1) f f' hf
  · subst h
    rw [ite_eq_right (Nat.lt_irrefl _), ite_eq_right (Nat.lt_irrefl _), Nat.sub_self]
    show min (crF m 0 f f') (crF m 0 f' f) = _
    rw [crF_eq hm 0 f f' hf, crF_eq hm 0 f' f hf']

namespace Loc
variable (L : Loc)
def wt : List Nat := L.g1 :: L.g2 :: L.G
/-- `∑ g o x` for the shifted values `x` of a type -/
noncomputable def hN (o : Nat) (a : Ent) : Nat := Nat.mul o (sumL (scale L.wt (nat o a.v)))
noncomputable def pairN (o m l : Nat) (a b : Ent) : Bool :=
  and (Nat.ble a.d b.d) (Nat.ble (Nat.add (Nat.add (Nat.mul L.E l) (Nat.mul (Nat.mul o o) (sumL L.wt))) (dotN (scale L.wt (nat o a.v)) (nat o b.v)))
    (Nat.add (Nat.mul L.E (crD m (Nat.sub b.d a.d) (uncode a.c) (uncode b.c))) (Nat.add (L.hN o a) (L.hN o b))))
/-- checks for a single type -/
noncomputable def oneN (o l s : Nat) (a : Ent) : Bool :=
  and (and (Nat.beq a.v.length L.wt.length) (a.v.all fun z => decide (0 ≤ z + o)))
    (and (decide ((1 + (a.v.headD 0 + a.v.tail.headD 0)) % 3 = 0))
      (Nat.ble (Nat.add (Nat.add (Nat.mul L.E l) (Nat.mul (Nat.mul o o) (sumL L.wt))) (dotN (scale L.wt (nat o a.v)) (nat o a.v))) (Nat.add (Nat.mul L.E s) (Nat.add (L.hN o a) (L.hN o a)))))
/-- everything that is checked for a list; `o` is larger than the absolute values of the functions -/
noncomputable def fast (o m l s : Nat) : Bool :=
  and (and (Nat.blt 0 L.E) (and (Nat.blt 0 L.g1) (Nat.blt 0 L.g2))) (and (Nat.blt (Nat.mul m m) 128) (and (L.F.all (L.oneN o l s)) (allP (L.pairN o m l) L.F)))
variable {L}
theorem P_nat {o l s : Nat} {a b : Ent} (ha : L.oneN o l s a = true) (hb : L.oneN o l s b = true) :
    L.P a b = (dotN (scale L.wt (nat o a.v)) (nat o b.v) : Int) - (L.hN o a : Int) - (L.hN o b : Int) + ((o * o * sumL L.wt : Nat) : Int) := by
  have good : ∀ {a : Ent}, L.oneN o l s a = true → a.v.length = L.wt.length ∧ ∀ z, z ∈ a.v → 0 ≤ z + o := by
    intro a ha
    unfold oneN at ha
    rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at ha
    exact ⟨Nat.eq_of_beq_eq_true ha.1.1, fun z hz => by have := ha.1.2 z hz; rw [decide_eq_true_eq] at this; exact this⟩
  obtain ⟨a1, a2⟩ := good ha
  obtain ⟨b1, b2⟩ := good hb
  have h := dot_low o L.wt (nat o a.v) (nat o b.v) (by rw [length_nat]; exact a1) (by rw [length_nat]; exact b1)
  rw [low_nat o a.v a2, low_nat o b.v b2] at h
  show dot L.wt a.v b.v = _
  rw [h]
  have e1 : (L.hN o a : Int) = o * (sumL (scale L.wt (nat o a.v)) : Int) := Int.natCast_mul _ _
  have e2 : (L.hN o b : Int) = o * (sumL (scale L.wt (nat o b.v)) : Int) := Int.natCast_mul _ _
  rw [e1, e2, Int.natCast_mul, Int.natCast_mul]
theorem fast_sound {o m l s : Nat} (h : L.fast o m l s = true) : L.Ok m l s := by
  unfold fast at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2, h3⟩, hm, h4, h5⟩ := h
  have hm : m * m < 128 := Nat.le_of_ble_eq_true hm
  rw [List.all_eq_true] at h4
  refine ⟨⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2, Nat.le_of_ble_eq_true h3⟩, fun a ha b hb => ?_, fun a ha => ?_, fun a ha => ?_⟩
  · refine allP_sound' (L.pairN o m l) (fun a b => L.oneN o l s a = true → L.oneN o l s b = true → ((L.E * l : Nat) : Int) + L.P a b ≤ ((L.E * a.cr m b : Nat) : Int)) (fun a b h ha hb => ?_) (fun a b h ha hb => ?_)
      L.F h5 a ha b hb (h4 a ha) (h4 b hb)
    · unfold pairN at h
      rw [Bool.and_eq_true] at h
      have h6 := Nat.le_of_ble_eq_true h.1
      have h7 : L.E * l + o * o * sumL L.wt + dotN (scale L.wt (nat o a.v)) (nat o b.v) ≤ L.E * crD m (b.d - a.d) (uncode a.c) (uncode b.c) + (L.hN o a + L.hN o b) := Nat.le_of_ble_eq_true h.2
      rw [crD_eq hm h6 (uncode a.c) (uncode b.c) (fun i _ => uncode_lt _ i) (fun i _ => uncode_lt _ i)] at h7
      rw [P_nat ha hb]
      have h8 : a.cr m b = crT m a.d (uncode a.c) b.d (uncode b.c) := rfl
      rw [h8]; omega
    · have := h hb ha
      unfold P Ent.cr at this ⊢
      rw [dot_symm, crT_symm]; exact this
  · have h6 := h4 a ha
    rw [P_nat h6 h6]
    unfold oneN at h6
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h6
    have h7 : L.E * l + o * o * sumL L.wt + dotN (scale L.wt (nat o a.v)) (nat o a.v) ≤ L.E * s + (L.hN o a + L.hN o a) := Nat.le_of_ble_eq_true h6.2.2
    omega
  · have h6 := h4 a ha
    unfold oneN at h6
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h6
    exact h6.2.1
end Loc

/-! ### Trees over all subsets -/
/-- tabulation of a function of subsets -/
noncomputable def tabF {α : Type} (d : Nat) : ((Nat → Bool) → α) → T α d :=
  Nat.rec (motive := fun d => ((Nat → Bool) → α) → T α d) (fun F => F fun _ => false) (fun d ih F => (ih fun s => F (updB s d false), ih fun s => F (updB s d true))) d
theorem look_tabF {α : Type} : ∀ (d : Nat) (F : (Nat → Bool) → α), (∀ s s' : Nat → Bool, (∀ i, i < d → s i = s' i) → F s = F s') → ∀ s, look d (tabF d F) s = F s
  | 0, F, h, s => h _ _ fun i hi => absurd hi (Nat.not_lt_zero _)
  | d + 1, F, h, s => by
    have loc : ∀ v, ∀ s s' : Nat → Bool, (∀ i, i < d → s i = s' i) → F (updB s d v) = F (updB s' d v) := by
      intro v s s' hs
      apply h; intro i hi
      by_cases e : i = d
      · simp [updB, e]
      · simp [updB, e]; exact hs i (by omega)
    have back : ∀ v, s d = v → F (updB s d v) = F s := by
      intro v hv
      apply h; intro i _
      by_cases e : i = d
      · simp [updB, e, hv]
      · simp [updB, e]
    show look d (bif s d then tabF d (fun s => F (updB s d true)) else tabF d (fun s => F (updB s d false))) s = F s
    cases hs : s d
    · exact (look_tabF d _ (loc false) s).trans (back _ hs)
    · exact (look_tabF d _ (loc true) s).trans (back _ hs)

/-! ### Digits by index -/
theorem ent_code (b : Nat) : ∀ (d x : Nat) (f : Nat → Nat), (∀ i, i < d → f i < 3) → ent b x (code d f) = dig b d x f
  | 0, x, _, _ => by
    show x / 2 ^ (b * 0) % 2 ^ b = x % 2 ^ b
    rw [Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  | d + 1, x, f, hf => by
    have hf' : ∀ i, i < d → f i < 3 := fun i hi => hf i (by omega)
    have hl := code_lt hf'
    have h3 := hf d (Nat.lt_succ_self d)
    -- the lower part of a number contains the first digits
    have low : ∀ y, ent b (y % 2 ^ (b * 3 ^ d)) (code d f) = ent b y (code d f) := by
      intro y
      show y % 2 ^ (b * 3 ^ d) / 2 ^ (b * code d f) % 2 ^ b = y / 2 ^ (b * code d f) % 2 ^ b
      obtain ⟨k, hk⟩ : ∃ k, 3 ^ d = code d f + 1 + k := ⟨3 ^ d - code d f - 1, by omega⟩
      have e : 2 ^ (b * 3 ^ d) = 2 ^ (b * code d f) * (2 ^ b * 2 ^ (b * k)) := by
        rw [← Nat.pow_add, ← Nat.pow_add, hk]; congr 1; grind
      rw [e, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]
    have up : ∀ y k, ent b y (code d f + k * 3 ^ d) = ent b (y / 2 ^ (b * (k * 3 ^ d))) (code d f) := by
      intro y k
      show y / 2 ^ (b * (code d f + k * 3 ^ d)) % 2 ^ b = y / 2 ^ (b * (k * 3 ^ d)) / 2 ^ (b * code d f) % 2 ^ b
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.mul_add, Nat.add_comm (b * code d f)]
    show ent b x (code d f + f d * 3 ^ d) = (match f d with
      | 0 => dig b d (x % BookCrossing.Num.W b d) f
      | 1 => dig b d (x / BookCrossing.Num.W b d % BookCrossing.Num.W b d) f
      | _ => dig b d (x / BookCrossing.Num.W b d / BookCrossing.Num.W b d) f)
    have eW : BookCrossing.Num.W b d = 2 ^ (b * 3 ^ d) := rfl
    rw [eW]
    match hx : f d, h3 with
    | 0, _ => show ent b x (code d f + 0 * 3 ^ d) = _; rw [Nat.zero_mul, Nat.add_zero, ← low, ent_code b d _ f hf']; rfl
    | 1, _ => show ent b x (code d f + 1 * 3 ^ d) = _; rw [up, Nat.one_mul, ← low, ent_code b d _ f hf']; rfl
    | 2, _ =>
      show ent b x (code d f + 2 * 3 ^ d) = _
      have e : 2 ^ (b * (2 * 3 ^ d)) = 2 ^ (b * 3 ^ d) * 2 ^ (b * 3 ^ d) := by rw [← Nat.pow_add]; congr 1; grind
      rw [up, e, ← Nat.div_div_eq_div_mul, ent_code b d _ f hf']; rfl

/-- crossings of a set of edges with itself -/
noncomputable def cXF (m : Nat) (s : Nat → Bool) : Nat := ent 7 (crow m 0 (fun i => bif s i then 0 else 1) 0 m) (mask (fun i => bif s i then 0 else 1) 0 m)
theorem cXF_eq {m : Nat} (hm : m * m < 128) (s : Nat → Bool) : cXF m s = cX m 0 s s := by
  have e : part (fun i => bif s i then 0 else 1) 0 = s := by
    funext i
    show ((bif s i then 0 else 1 : Nat) == 0) = s i
    cases s i <;> rfl
  unfold cXF
  rw [ent_eq, crow_eq, e]
  exact fld_packS 7 m _ (fun s' => Nat.lt_of_le_of_lt (cX_le m 0 s s') hm) (fun s1 s2 h => cX_congr m 0 s h) _

namespace CC
variable (C : CC)
/-- part of the value of a function that belongs to one page -/
def val1 (φ : CFn) (s : Nat → Bool) : Int := (fld C.b C.m (φ.lit 0) s : Int) - φ.o
def lin1 (s : Nat → Bool) : List CFn → List Int → Int
  | φ :: K, a :: L => (φ.e : Int) * (a * C.val1 φ s) + lin1 s K L
  | _, _ => 0
variable {C}
theorem val_split (φ : CFn) (f : Nat → Nat) : C.val φ f = C.val1 φ (part f 0) + (C.val1 φ (part f 1) + C.val1 φ (part f 2)) := by
  unfold val vT val1 tv; omega
theorem lin_split (f : Nat → Nat) : ∀ (K : List CFn) (L : List Int), C.lin f K L = C.lin1 (part f 0) K L + (C.lin1 (part f 1) K L + C.lin1 (part f 2) K L)
  | [], L => by cases L <;> rfl
  | φ :: K, [] => rfl
  | φ :: K, a :: L => by
    simp only [lin, lin1]
    rw [lin_split f K L, val_split]
    simp only [Int.mul_add]; omega
theorem lin1_congr {s s' : Nat → Bool} (h : ∀ i, i < C.m → s i = s' i) : ∀ (K : List CFn) (L : List Int), C.lin1 s K L = C.lin1 s' K L
  | [], L => by cases L <;> rfl
  | φ :: K, [] => rfl
  | φ :: K, a :: L => by
    simp only [lin1, val1]
    rw [lin1_congr h K L, fld_congr C.b C.m (φ.lit 0) s s' h]
end CC
end BookCrossing.Cyclic
