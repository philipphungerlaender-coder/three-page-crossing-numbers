import BookCrossing.Num.Tree
/-! Large natural numbers whose digits in base `2 ^ b` are the values of a function on all partitions of `{0, …, d - 1}` into three parts.
A partition is given by a function `f : Nat → Nat` with values below 3 (part number of every element). -/
namespace BookCrossing.Num
open BookCrossing

def W (b d : Nat) : Nat := Nat.pow 2 (Nat.mul b (Nat.pow 3 d))
def Wm (b d : Nat) : Nat := Nat.sub (W b d) 1
def upd (f : Nat → Nat) (d x : Nat) : Nat → Nat := fun i => if i = d then x else f i

/-- the number with digits `F f` -/
def pack (b : Nat) : (d : Nat) → ((Nat → Nat) → Nat) → Nat
  | 0, F => F fun _ => 0
  | d + 1, F => pack b d (fun f => F (upd f d 0)) + W b d * (pack b d (fun f => F (upd f d 1)) + W b d * pack b d (fun f => F (upd f d 2)))

/-- `x + W * (y + W * z)`, computed without intermediate numbers that end in many zeros (the kernel hashes numbers by their last 64 bits) -/
def join (b d x y z : Nat) : Nat :=
  let u := Nat.add (Nat.add y z) (Nat.mul (Wm b d) z)
  Nat.add (Nat.add x u) (Nat.mul (Wm b d) u)

/-- the digit of a partition is the entry of the table at part number `q` -/
def expand (b q : Nat) : (d : Nat) → T Nat d → Nat
  | 0, t => t
  | d + 1, t =>
    let x := expand b q d t.1
    let y := expand b q d t.2
    match q with
    | 0 => join b d y x x
    | 1 => join b d x y x
    | _ => join b d x x y

def ones (b : Nat) : Nat → Nat
  | 0 => 1
  | d + 1 => join b d (ones b d) (ones b d) (ones b d)

theorem W_pos (b d : Nat) : 0 < W b d := Nat.pow_pos (by decide)

theorem join_eq (b d x y z : Nat) : join b d x y z = x + W b d * (y + W b d * z) := by
  have h : W b d = Wm b d + 1 := by
    have := W_pos b d
    show W b d = (W b d - 1) + 1; omega
  show (x + ((y + z) + Wm b d * z)) + Wm b d * ((y + z) + Wm b d * z) = _
  rw [h]
  generalize Wm b d = w
  grind

theorem W_succ (b d : Nat) : W b (d + 1) = W b d * (W b d * W b d) := by
  show 2 ^ (b * 3 ^ (d + 1)) = 2 ^ (b * 3 ^ d) * (2 ^ (b * 3 ^ d) * 2 ^ (b * 3 ^ d))
  rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; rw [Nat.pow_succ]; grind

theorem pack_add (b : Nat) : ∀ (d : Nat) (F G : (Nat → Nat) → Nat), pack b d (fun f => F f + G f) = pack b d F + pack b d G
  | 0, _, _ => rfl
  | d + 1, F, G => by
    simp only [pack, pack_add b d]
    generalize W b d = w
    grind

theorem pack_smul (b c : Nat) : ∀ (d : Nat) (F : (Nat → Nat) → Nat), pack b d (fun f => c * F f) = c * pack b d F
  | 0, _ => rfl
  | d + 1, F => by
    simp only [pack, pack_smul b c d]
    generalize W b d = w
    grind

theorem pack_ones (b : Nat) : ∀ d : Nat, pack b d (fun _ => 1) = ones b d
  | 0 => rfl
  | d + 1 => by simp only [pack, pack_ones b d, ones, join_eq]

theorem pack_const (b c d : Nat) : pack b d (fun _ => c) = c * ones b d := by
  have h := pack_smul b c d (fun _ => 1)
  rw [pack_ones] at h
  simpa using h

theorem pack_congr {b d : Nat} {F G : (Nat → Nat) → Nat} (h : ∀ f, F f = G f) : pack b d F = pack b d G := by
  have : F = G := funext h
  rw [this]

theorem look_upd {α : Type} (d : Nat) (t : T α (d + 1)) (f : Nat → Nat) (x q : Nat) :
    look (d + 1) t (fun i => upd f d x i == q) = look d (bif x == q then t.2 else t.1) fun i => f i == q := by
  show look d (bif upd f d x d == q then t.2 else t.1) _ = _
  have h : upd f d x d = x := by simp [upd]
  rw [h]
  exact look_congr d _ _ _ fun i hi => by simp [upd, Nat.ne_of_lt hi]

theorem pack_expand (b q : Nat) (hq : q < 3) : ∀ (d : Nat) (t : T Nat d), pack b d (fun f => look d t fun i => f i == q) = expand b q d t
  | 0, _ => rfl
  | d + 1, t => by
    simp only [pack, look_upd]
    match q, hq with
    | 0, h => simp only [expand, join_eq]; simp only [← pack_expand b 0 h d]; rfl
    | 1, h => simp only [expand, join_eq]; simp only [← pack_expand b 1 h d]; rfl
    | 2, h => simp only [expand, join_eq]; simp only [← pack_expand b 2 h d]; rfl

/-- a function that only depends on the values below `d` -/
def Local (d : Nat) (F : (Nat → Nat) → Nat) : Prop := ∀ f f' : Nat → Nat, (∀ i, i < d → f i = f' i) → F f = F f'

theorem local_upd {d : Nat} {F : (Nat → Nat) → Nat} (h : Local (d + 1) F) (x : Nat) : Local d fun f => F (upd f d x) := by
  intro f f' hf
  apply h
  intro i hi
  by_cases e : i = d
  · simp [upd, e]
  · simp [upd, e]; exact hf i (by omega)

theorem three_lt {w a b c : Nat} (ha : a < w) (hb : b < w) (hc : c < w) : a + w * (b + w * c) < w * (w * w) := by
  have h1 : b + w * c < w * w := by
    calc b + w * c < w + w * c := by omega
      _ = w * (c + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      _ ≤ w * w := Nat.mul_le_mul_left _ hc
  calc a + w * (b + w * c) < w + w * (b + w * c) := by omega
    _ = w * (b + w * c + 1) := by rw [Nat.mul_add _ _ 1, Nat.mul_one, Nat.add_comm]
    _ ≤ w * (w * w) := Nat.mul_le_mul_left _ h1

theorem pack_lt (b : Nat) : ∀ (d : Nat) (F : (Nat → Nat) → Nat), (∀ f, F f < 2 ^ b) → pack b d F < W b d
  | 0, F, h => by
    show F _ < 2 ^ (b * 3 ^ 0)
    simpa using h fun _ => 0
  | d + 1, F, h => by
    rw [W_succ]
    exact three_lt (pack_lt b d _ fun f => h _) (pack_lt b d _ fun f => h _) (pack_lt b d _ fun f => h _)

theorem split_mod {w a b : Nat} (ha : a < w) : (a + w * b) % w = a := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
theorem split_div {w a b : Nat} (ha : a < w) : (a + w * b) / w = b := by
  have hp : 0 < w := by omega
  rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt ha, Nat.zero_add]

theorem land_split {w a b a' b' : Nat} (k : Nat) (hw : w = 2 ^ k) (ha : a < w) (ha' : a' < w) (h : (a + w * b) &&& (a' + w * b') = a' + w * b') :
    a &&& a' = a' ∧ b &&& b' = b' := by
  have m1 : (a + w * b) % w = a := split_mod ha
  have m2 : (a' + w * b') % w = a' := split_mod ha'
  have d1 : (a + w * b) / w = b := split_div ha
  have d2 : (a' + w * b') / w = b' := split_div ha'
  constructor
  · have := congrArg (· % w) h
    simp only [hw, Nat.and_mod_two_pow] at this
    rw [← hw, m1, m2] at this; exact this
  · have := congrArg (· / w) h
    simp only [hw, Nat.and_div_two_pow] at this
    rw [← hw, d1, d2] at this; exact this

theorem lor_split {w a b a' b' : Nat} (k : Nat) (hw : w = 2 ^ k) (ha : a < w) (ha' : a' < w) :
    (a + w * b) ||| (a' + w * b') = (a ||| a') + w * (b ||| b') := by
  have m1 : (a + w * b) % w = a := split_mod ha
  have m2 : (a' + w * b') % w = a' := split_mod ha'
  have d1 : (a + w * b) / w = b := split_div ha
  have d2 : (a' + w * b') / w = b' := split_div ha'
  have e1 : ((a + w * b) ||| (a' + w * b')) % w = a ||| a' := by
    rw [hw, Nat.or_mod_two_pow, ← hw, m1, m2]
  have e2 : ((a + w * b) ||| (a' + w * b')) / w = b ||| b' := by
    rw [hw, Nat.or_div_two_pow, ← hw, d1, d2]
  have := Nat.mod_add_div ((a + w * b) ||| (a' + w * b')) w
  rw [e1, e2] at this; exact this.symm

theorem pack_or (b : Nat) : ∀ (d : Nat) (F G : (Nat → Nat) → Nat), (∀ f, F f < 2 ^ b) → (∀ f, G f < 2 ^ b) →
    pack b d F ||| pack b d G = pack b d fun f => F f ||| G f
  | 0, _, _, _, _ => rfl
  | d + 1, F, G, hF, hG => by
    simp only [pack]
    rw [lor_split (w := W b d) (b * 3 ^ d) rfl (pack_lt b d _ fun f => hF _) (pack_lt b d _ fun f => hG _),
      lor_split (w := W b d) (b * 3 ^ d) rfl (pack_lt b d _ fun f => hF _) (pack_lt b d _ fun f => hG _),
      pack_or b d _ _ (fun f => hF _) (fun f => hG _), pack_or b d _ _ (fun f => hF _) (fun f => hG _), pack_or b d _ _ (fun f => hF _) (fun f => hG _)]

theorem ones_lt {b h : Nat} (hh : h < 2 ^ b) (d : Nat) : h * ones b d < W b d := by
  rw [← pack_const]
  exact pack_lt b d _ fun _ => hh

/-- if the top bit of every digit is set, every digit is at least `2 ^ c`, where `b = c + 1` -/
theorem digits_ge (c : Nat) : ∀ (d : Nat) (F : (Nat → Nat) → Nat), Local d F → (∀ f, F f < 2 ^ (c + 1)) →
    pack (c + 1) d F &&& (2 ^ c * ones (c + 1) d) = 2 ^ c * ones (c + 1) d → ∀ f : Nat → Nat, (∀ i, i < d → f i < 3) → 2 ^ c ≤ F f
  | 0, F, hl, _, hh, f, _ => by
    have e : F f = pack (c + 1) 0 F := hl f _ fun i hi => absurd hi (Nat.not_lt_zero i)
    have : 2 ^ c * ones (c + 1) 0 ≤ pack (c + 1) 0 F := by rw [← hh]; exact Nat.and_le_left
    rw [e]; simpa [ones] using this
  | d + 1, F, hl, hb, hh, f, hf => by
    have hlt : 2 ^ c < 2 ^ (c + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self c)
    have eo : 2 ^ c * ones (c + 1) (d + 1) = 2 ^ c * ones (c + 1) d + W (c + 1) d * (2 ^ c * ones (c + 1) d + W (c + 1) d * (2 ^ c * ones (c + 1) d)) := by
      simp only [ones, join_eq]; generalize ones (c + 1) d = o; generalize W (c + 1) d = w; generalize 2 ^ c = h
      grind
    rw [eo] at hh
    simp only [pack] at hh
    have ol := ones_lt hlt d
    obtain ⟨h0, h12⟩ := land_split ((c + 1) * 3 ^ d) rfl (pack_lt _ d _ fun f => hb _) ol hh
    obtain ⟨h1, h2⟩ := land_split ((c + 1) * 3 ^ d) rfl (pack_lt _ d _ fun f => hb _) ol h12
    have key : ∀ x, pack (c + 1) d (fun f => F (upd f d x)) &&& (2 ^ c * ones (c + 1) d) = 2 ^ c * ones (c + 1) d → f d = x → 2 ^ c ≤ F f := by
      intro x hh' hx
      have e : F f = F (upd f d x) := hl _ _ fun i hi => by
        by_cases e : i = d
        · simp [upd, e, hx]
        · simp [upd, e]
      rw [e]
      exact digits_ge c d (fun f => F (upd f d x)) (local_upd hl x) (fun f => hb _) hh' f fun i hi => hf i (Nat.lt_succ_of_lt hi)
    have h3 := hf d (Nat.lt_succ_self d)
    match hx : f d, h3 with
    | 0, _ => exact key 0 h0 hx
    | 1, _ => exact key 1 h1 hx
    | 2, _ => exact key 2 h2 hx

/-- all digits of `n` or of `k` have their top bit set -/
def okN (h n : Nat) : Bool := Nat.beq (Nat.land n h) h

theorem okN_or {c d : Nat} {F G : (Nat → Nat) → Nat} (lF : Local d F) (lG : Local d G) (hF : ∀ f, F f < 2 ^ (c + 1)) (hG : ∀ f, G f < 2 ^ (c + 1))
    (h : okN (Nat.mul (Nat.pow 2 c) (ones (c + 1) d)) (Nat.lor (pack (c + 1) d F) (pack (c + 1) d G)) = true) (f : Nat → Nat) (hf : ∀ i, i < d → f i < 3) :
    2 ^ c ≤ F f ∨ 2 ^ c ≤ G f := by
  have h1 : (pack (c + 1) d F ||| pack (c + 1) d G) &&& (2 ^ c * ones (c + 1) d) = 2 ^ c * ones (c + 1) d := Nat.eq_of_beq_eq_true h
  rw [pack_or _ _ _ _ hF hG] at h1
  have h2 := digits_ge c d (fun f => F f ||| G f) (fun f f' e => by show F f ||| G f = F f' ||| G f'; rw [lF f f' e, lG f f' e]) (fun f => Nat.or_lt_two_pow (hF f) (hG f)) h1 f hf
  rcases Nat.lt_or_ge (F f) (2 ^ c) with h3 | h3
  · rcases Nat.lt_or_ge (G f) (2 ^ c) with h4 | h4
    · exact absurd h2 (Nat.not_le_of_lt (Nat.or_lt_two_pow h3 h4))
    · exact Or.inr h4
  · exact Or.inl h3

theorem okN_one {c d : Nat} {F : (Nat → Nat) → Nat} (lF : Local d F) (hF : ∀ f, F f < 2 ^ (c + 1))
    (h : okN (Nat.mul (Nat.pow 2 c) (ones (c + 1) d)) (pack (c + 1) d F) = true) (f : Nat → Nat) (hf : ∀ i, i < d → f i < 3) : 2 ^ c ≤ F f :=
  digits_ge c d F lF hF (Nat.eq_of_beq_eq_true h) f hf

end BookCrossing.Num
