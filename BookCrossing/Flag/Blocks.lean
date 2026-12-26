import BookCrossing.Flag.EvalSound
import BookCrossing.Flag.Rows
import BookCrossing.Flag.Fast
/-! The numbers `gram3`, `gram4`, `symA`, `symB` have the sums of products as digits, and the terms are obtained from them by rearrangements of the digits. -/
namespace BookCrossing.Flag
open BookCrossing BookCrossing.Num

/-! ## Sums over pages -/
theorem PS_nonneg : ∀ (L : List Nat) (F : (Nat → Nat) → Int) (f : Nat → Nat), (∀ u, 0 ≤ F u) → 0 ≤ PS L F f
  | [], F, f, h => h f
  | e :: L, F, f, h => by
    simp only [PS]
    unfold st
    cases Nat.blt e 8
    · exact PS_nonneg L F _ h
    · have hw : 0 ≤ (W 48 e : Int) := Int.natCast_nonneg _
      have h0 := PS_nonneg L F (upd f e 0) h
      have h1 := PS_nonneg L F (upd f e 1) h
      have h2 := PS_nonneg L F (upd f e 2) h
      exact Int.add_nonneg h0 (Int.mul_nonneg hw (Int.add_nonneg h1 (Int.mul_nonneg hw h2)))
/-- only functions with values below 3 occur -/
theorem PS_congr3 : ∀ (L : List Nat) {F G : (Nat → Nat) → Int}, (∀ f, (∀ e, f e < 3) → F f = G f) → ∀ v : Nat → Nat, (∀ e, v e < 3) → PS L F v = PS L G v
  | [], F, G, h, v, hv => h v hv
  | e :: L, F, G, h, v, hv => by
    have key : ∀ x, x < 3 → PS L F (upd v e x) = PS L G (upd v e x) := fun x hx => PS_congr3 L h _ fun i => by
      unfold upd; split
      · exact hx
      · exact hv i
    simp only [PS]
    unfold st
    cases Nat.blt e 8
    · exact key _ (hv e)
    · simp only [Bool.cond_true]; rw [key 0 (by decide), key 1 (by decide), key 2 (by decide)]
/-- `F` only depends on the variables in `R`, and `f` and `v` agree on them, except where all pages are used -/
theorem PS_base {R : Nat → Prop} {F : (Nat → Nat) → Int} (hF : ∀ f f' : Nat → Nat, (∀ i, R i → f i = f' i) → F f = F f') :
    ∀ (L : List Nat) (f v : Nat → Nat), (∀ i, R i → (i ∈ L ∧ i < 8) ∨ f i = v i) → PS L F f = PS L F v
  | [], f, v, h => hF f v fun i hi => by
    rcases h i hi with h | h
    · cases h.1
    · exact h
  | e :: L, f, v, h => by
    simp only [PS]
    unfold st
    cases he : Nat.blt e 8
    · have hf : ∀ g : Nat → Nat, upd g e (g e) = g := fun g => by
        funext i; simp only [upd]; split
        · rename_i c; rw [c]
        · rfl
      simp only [Bool.cond_false, hf]
      refine PS_base hF L f v fun i hi => ?_
      rcases h i hi with ⟨h1, h2⟩ | h1
      · rcases List.mem_cons.1 h1 with c | c
        · rw [c] at h2; rw [blt_true.2 h2] at he; cases he
        · exact Or.inl ⟨c, h2⟩
      · exact Or.inr h1
    · have key : ∀ x, PS L F (upd f e x) = PS L F (upd v e x) := fun x => PS_base hF L _ _ fun i hi => by
        by_cases c : i = e
        · subst c; right; rw [upd_self, upd_self]
        · rcases h i hi with ⟨h1, h2⟩ | h1
          · rcases List.mem_cons.1 h1 with c' | c'
            · exact absurd c' c
            · exact Or.inl ⟨c', h2⟩
          · right; rw [upd_ne c, upd_ne c, h1]
      simp only [Bool.cond_true, key]
theorem addN_cast (a b : Nat) : ((Nat.add a b : Nat) : Int) = (a : Int) + b := Int.natCast_add a b
theorem mulN_cast (a b : Nat) : ((Nat.mul a b : Nat) : Int) = (a : Int) * b := Int.natCast_mul a b
theorem PS_const (r : Int) (L : List Nat) (f : Nat → Nat) : PS L (fun _ => r) f = r * PS L (fun _ => 1) f := by
  have h := PS_smul r L (fun _ => 1) f
  simpa using h

/-! ## The products of the rows -/
theorem Kg_int : (Kg : Int) = 1099511627776 := rfl
theorem sq3_K {T : List (List Nat)} (hT : T.length ≤ 1024) (p : Nat → Nat) (g a b c g' a' b' c' : Nat) : 0 ≤ sq3 T p g a b c g' a' b' c' + Kg ∧ sq3 T p g a b c g' a' b' c' + Kg ≤ 2 * Kg := by
  have h := sq3_bound hT p g a b c g' a' b' c'
  rw [Kg_int]; omega
theorem sq4_K {T : List (List Nat)} (hT : T.length ≤ 1024) (p : Nat → Nat) (g a b c d g' a' b' c' d' : Nat) : 0 ≤ sq4 T p g a b c d g' a' b' c' d' + Kg ∧ sq4 T p g a b c d g' a' b' c' d' + Kg ≤ 2 * Kg := by
  have h := sq4_bound hT p g a b c d g' a' b' c' d'
  rw [Kg_int]; omega
/-- parts of parts -/
theorem dig_sl (X m q r : Nat) (h : r < m) : dig (sl m q X) r = dig X (m * q + r) := by
  show ((X >>> (16 * (m * q))) &&& (2 ^ (16 * m) - 1)) >>> (16 * r) % 65536 = X >>> (16 * (m * q + r)) % 65536
  rw [Nat.and_two_pow_sub_one_eq_mod, show 65536 = 2 ^ 16 from rfl]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hi : i < 16
  · have h1 : 16 * r + i < 16 * m := by omega
    have h2 : 16 * (m * q) + (16 * r + i) = 16 * (m * q + r) + i := by rw [Nat.mul_add]; omega
    simp only [hi, h1, decide_true, Bool.true_and, h2]
  · simp only [hi, decide_false, Bool.false_and]
theorem dig_one (X q : Nat) : sl 1 q X = dig X q := by
  show (X >>> (16 * (1 * q))) &&& (2 ^ 16 - 1) = X >>> (16 * q) % 65536
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.one_mul]
theorem stN_congr3 {e : Nat} (he : Nat.blt e 8 = true) {g h : Nat → Nat} (H : ∀ x, x < 3 → g x = h x) (a b : Nat) : stN e a g = stN e b h := by
  unfold stN; simp only [he, Bool.cond_true]; rw [H 0 (by decide), H 1 (by decide), H 2 (by decide)]
theorem sA_stN {e : Nat} (he : Nat.blt e 8 = true) (m : Nat) (G : Nat → Nat) (X : Nat) : sA e m G X = stN e 0 fun x => G (sl m x X) := by
  unfold stN sA; simp only [he, Bool.cond_true]
theorem spr3_eq {e0 e1 e2 : Nat} (h0 : Nat.blt e0 8 = true) (h1 : Nat.blt e1 8 = true) (h2 : Nat.blt e2 8 = true) (X a0 a1 a2 : Nat) : spr3 e0 e1 e2 X = pv3 nid X e0 e1 e2 a0 a1 a2 := by
  unfold spr3 pv3
  rw [sA_stN h0]
  refine stN_congr3 h0 (fun x hx => ?_) _ _
  rw [sA_stN h1]
  refine stN_congr3 h1 (fun y hy => ?_) _ _
  rw [sA_stN h2]
  refine stN_congr3 h2 (fun z hz => ?_) _ _
  show sl 1 z (sl 3 y (sl 9 x X)) = dig X (9 * x + 3 * y + z)
  rw [dig_one, dig_sl _ _ _ _ hz, dig_sl _ _ _ _ (by omega), Nat.add_assoc]
theorem spr4_eq {e0 e1 e2 e3 : Nat} (h0 : Nat.blt e0 8 = true) (h1 : Nat.blt e1 8 = true) (h2 : Nat.blt e2 8 = true) (h3 : Nat.blt e3 8 = true) (X a0 a1 a2 a3 : Nat) :
    spr4 e0 e1 e2 e3 X = pv4 nid X e0 e1 e2 e3 a0 a1 a2 a3 := by
  unfold spr4 pv4
  rw [sA_stN h0]
  refine stN_congr3 h0 (fun x hx => ?_) _ _
  rw [sA_stN h1]
  refine stN_congr3 h1 (fun y hy => ?_) _ _
  rw [sA_stN h2]
  refine stN_congr3 h2 (fun z hz => ?_) _ _
  rw [sA_stN h3]
  refine stN_congr3 h3 (fun w hw => ?_) _ _
  show sl 1 w (sl 3 z (sl 9 y (sl 27 x X))) = dig X (27 * x + (9 * y + 3 * z + w))
  rw [dig_one, dig_sl _ _ _ _ hw, dig_sl _ _ _ _ (by omega), dig_sl _ _ _ _ (by omega), Nat.add_assoc (9 * y)]
theorem ix_eq {α : Type} (d : α) : ∀ (l : List α) (g : Nat), ix d l g = gl d l g
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, g + 1 => ix_eq d l g
theorem nsumK_eq (F : List Nat → Nat) : ∀ T, nsumK F T = nsum F T
  | [] => rfl
  | R :: T => by
    show Nat.add (F R) (nsumK F T) = Nat.add (F R) (nsum F T)
    rw [nsumK_eq F T]
theorem ix_ent (R : List Nat) (g : Nat) : ix 0 R g = ent R g := ix_eq 0 R g
theorem add_off (P C K J Q : Nat) : Nat.sub (Nat.add P (Nat.mul (Nat.add C K) J)) Q = Nat.sub (Nat.add (Nat.add P (Nat.mul C J)) (Nat.mul K J)) Q := by
  show P + (C + K) * J - Q = P + C * J + K * J - Q
  rw [Nat.add_mul, Nat.add_assoc]
theorem gram3_eq (T : List (List Nat)) (g g' : Nat) (f : Nat → Nat) :
    gram3 T g g' = Nat.sub (Nat.add (fA3 T nid g g' 5 4 3 2 1 0 (f 5) (f 4) (f 3) (f 2) (f 1) (f 0)) (Nat.mul Kg (Nat.mul (one3 5 4 3) (one3 2 1 0)))) (fB3 T nid g g' 5 4 3 2 1 0 (f 5) (f 4) (f 3) (f 2) (f 1) (f 0)) := by
  unfold gram3 fA3 fB3
  simp only [nsumK_eq, ix_ent, sf3_eq (e0 := 5) (e1 := 4) (e2 := 3) (by decide) (by decide) (by decide), sf3_eq (e0 := 2) (e1 := 1) (e2 := 0) (by decide) (by decide) (by decide), spr3_eq (e0 := 5) (e1 := 4) (e2 := 3) (by decide) (by decide) (by decide) _ (f 5) (f 4) (f 3), spr3_eq (e0 := 2) (e1 := 1) (e2 := 0) (by decide) (by decide) (by decide) _ (f 2) (f 1) (f 0)]
  exact add_off _ _ _ _ _
theorem gram4_eq (T : List (List Nat)) (g g' : Nat) (f : Nat → Nat) :
    gram4 T g g' = Nat.sub (Nat.add (fA4 T nid g g' 7 6 5 4 3 2 1 0 (f 7) (f 6) (f 5) (f 4) (f 3) (f 2) (f 1) (f 0)) (Nat.mul Kg (Nat.mul (one4 7 6 5 4) (one4 3 2 1 0))))
      (fB4 T nid g g' 7 6 5 4 3 2 1 0 (f 7) (f 6) (f 5) (f 4) (f 3) (f 2) (f 1) (f 0)) := by
  unfold gram4 fA4 fB4
  simp only [nsumK_eq, ix_ent, sf4_eq (e0 := 7) (e1 := 6) (e2 := 5) (e3 := 4) (by decide) (by decide) (by decide) (by decide) (by decide), sf4_eq (e0 := 3) (e1 := 2) (e2 := 1) (e3 := 0) (by decide) (by decide) (by decide) (by decide) (by decide), spr4_eq (e0 := 7) (e1 := 6) (e2 := 5) (e3 := 4) (by decide) (by decide) (by decide) (by decide) _ (f 7) (f 6) (f 5) (f 4), spr4_eq (e0 := 3) (e1 := 2) (e2 := 1) (e3 := 0) (by decide) (by decide) (by decide) (by decide) _ (f 3) (f 2) (f 1) (f 0)]
  exact add_off _ _ _ _ _
theorem gram3_int {T : List (List Nat)} (hT : T.length ≤ 1024) (g g' : Nat) (f : Nat → Nat) :
    ((gram3 T g g' : Nat) : Int) = PS (down 6) (fun u => sq3 T nid g (u 5) (u 4) (u 3) g' (u 2) (u 1) (u 0) + Kg) f := by
  have h1 := fA_fB3 T nid g g' 5 4 3 2 1 0 (f 5) (f 4) (f 3) (f 2) (f 1) (f 0)
  rw [← pv3_mul T nid g g' 5 4 3 2 1 0 (by decide) f] at h1
  have h2 : ((Nat.mul Kg (Nat.mul (one3 5 4 3) (one3 2 1 0)) : Nat) : Int) = PS (down 6) (fun _ => (Kg : Int)) f := by
    rw [mulN_cast, mulN_cast, one3_eq 5 4 3 f, one3_eq 2 1 0 f, PS_const (Kg : Int)]
    have h3 := PS_mul [5, 4, 3] [2, 1, 0] (fun _ => 1) (fun _ => 1) f (by decide) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    rw [← h3]
    exact congrArg (fun a => (Kg : Int) * a) (PS_congr (fun _ => Int.mul_one 1) (down 6) f)
  have h3 := PS_add (down 6) (fun u => sq3 T nid g (u 5) (u 4) (u 3) g' (u 2) (u 1) (u 0)) (fun _ => (Kg : Int)) f
  have h4 := PS_nonneg (down 6) (fun u => sq3 T nid g (u 5) (u 4) (u 3) g' (u 2) (u 1) (u 0) + Kg) f fun u => (sq3_K hT _ _ _ _ _ _ _ _ _).1
  rw [h3] at h4
  rw [h3]
  have h5 : PS (down 6) (fun u => sq3 T nid g (u 5) (u 4) (u 3) g' (u 2) (u 1) (u 0)) f = PS [5, 4, 3, 2, 1, 0] (fun u => sq3 T nid g (u 5) (u 4) (u 3) g' (u 2) (u 1) (u 0)) f := rfl
  rw [h5, ← h1, ← h2] at h4 ⊢
  rw [gram3_eq T g g' f]
  generalize fA3 T nid g g' 5 4 3 2 1 0 (f 5) (f 4) (f 3) (f 2) (f 1) (f 0) = a at *
  generalize fB3 T nid g g' 5 4 3 2 1 0 (f 5) (f 4) (f 3) (f 2) (f 1) (f 0) = b at *
  generalize Nat.mul Kg (Nat.mul (one3 5 4 3) (one3 2 1 0)) = c at *
  show ((a + c - b : Nat) : Int) = _
  omega
theorem gram4_int {T : List (List Nat)} (hT : T.length ≤ 1024) (g g' : Nat) (f : Nat → Nat) :
    ((gram4 T g g' : Nat) : Int) = PS (down 8) (fun u => sq4 T nid g (u 7) (u 6) (u 5) (u 4) g' (u 3) (u 2) (u 1) (u 0) + Kg) f := by
  have h1 := fA_fB4 T nid g g' 7 6 5 4 3 2 1 0 (f 7) (f 6) (f 5) (f 4) (f 3) (f 2) (f 1) (f 0)
  rw [← pv4_mul T nid g g' 7 6 5 4 3 2 1 0 (by decide) f] at h1
  have h2 : ((Nat.mul Kg (Nat.mul (one4 7 6 5 4) (one4 3 2 1 0)) : Nat) : Int) = PS (down 8) (fun _ => (Kg : Int)) f := by
    rw [mulN_cast, mulN_cast, one4_eq 7 6 5 4 f, one4_eq 3 2 1 0 f, PS_const (Kg : Int)]
    have h3 := PS_mul [7, 6, 5, 4] [3, 2, 1, 0] (fun _ => 1) (fun _ => 1) f (by decide) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    rw [← h3]
    exact congrArg (fun a => (Kg : Int) * a) (PS_congr (fun _ => Int.mul_one 1) (down 8) f)
  have h3 := PS_add (down 8) (fun u => sq4 T nid g (u 7) (u 6) (u 5) (u 4) g' (u 3) (u 2) (u 1) (u 0)) (fun _ => (Kg : Int)) f
  have h4 := PS_nonneg (down 8) (fun u => sq4 T nid g (u 7) (u 6) (u 5) (u 4) g' (u 3) (u 2) (u 1) (u 0) + Kg) f fun u => (sq4_K hT _ _ _ _ _ _ _ _ _ _ _).1
  rw [h3] at h4
  rw [h3]
  have h5 : PS (down 8) (fun u => sq4 T nid g (u 7) (u 6) (u 5) (u 4) g' (u 3) (u 2) (u 1) (u 0)) f = PS [7, 6, 5, 4, 3, 2, 1, 0] (fun u => sq4 T nid g (u 7) (u 6) (u 5) (u 4) g' (u 3) (u 2) (u 1) (u 0)) f := rfl
  rw [h5, ← h1, ← h2] at h4 ⊢
  rw [gram4_eq T g g' f]
  generalize fA4 T nid g g' 7 6 5 4 3 2 1 0 (f 7) (f 6) (f 5) (f 4) (f 3) (f 2) (f 1) (f 0) = a at *
  generalize fB4 T nid g g' 7 6 5 4 3 2 1 0 (f 7) (f 6) (f 5) (f 4) (f 3) (f 2) (f 1) (f 0) = b at *
  generalize Nat.mul Kg (Nat.mul (one4 7 6 5 4) (one4 3 2 1 0)) = c at *
  show ((a + c - b : Nat) : Int) = _
  omega
end BookCrossing.Flag
