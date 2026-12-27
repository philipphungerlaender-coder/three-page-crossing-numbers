import BookCrossing.OnePage.Lists
/-! The same computations written with recursors. The kernel evaluates them with less memory, because it creates fewer intermediate terms.
All digits of two numbers are compared with one subtraction. -/
namespace BookCrossing.OnePage
open BookCrossing

noncomputable def nsumR {ι : Type} (F : ι → Nat) (L : List ι) : Nat := List.rec (motive := fun _ => Nat) 0 (fun a _ ih => Nat.add (F a) ih) L
theorem nsumR_eq {ι : Type} (F : ι → Nat) : ∀ L : List ι, nsumR F L = nsum F L
  | [] => rfl
  | a :: L => by show Nat.add (F a) (nsumR F L) = Nat.add (F a) (nsum F L); rw [nsumR_eq F L]
noncomputable def repR (b d : Nat) : Nat := Nat.rec (motive := fun _ => Nat) 1 (fun d ih => Nat.add ih (Nat.mul (W b d) ih)) d
theorem repR_eq (b : Nat) : ∀ d : Nat, repR b d = rep b d
  | 0 => rfl
  | d + 1 => by show Nat.add (repR b d) (Nat.mul (W b d) (repR b d)) = _; rw [repR_eq b d]; rfl
noncomputable def maskR (c b p q : Nat) (x y : Bool) (d : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) c (fun d ih =>
    bif Nat.beq d p then (bif x then Nat.mul (W b d) ih else ih) else bif Nat.beq d q then (bif y then Nat.mul (W b d) ih else ih) else Nat.add ih (Nat.mul (W b d) ih)) d
theorem maskR_eq (c b p q : Nat) (x y : Bool) : ∀ d : Nat, maskR c b p q x y d = mask c b p q x y d
  | 0 => rfl
  | d + 1 => by
    show (bif Nat.beq d p then (bif x then Nat.mul (W b d) (maskR c b p q x y d) else maskR c b p q x y d) else bif Nat.beq d q then (bif y then Nat.mul (W b d) (maskR c b p q x y d) else maskR c b p q x y d)
      else Nat.add (maskR c b p q x y d) (Nat.mul (W b d) (maskR c b p q x y d))) = _
    rw [maskR_eq c b p q x y d]; rfl
noncomputable def bitR (b p d : Nat) : Nat := Nat.rec (motive := fun _ => Nat) 1 (fun d ih => bif Nat.beq d p then Nat.mul (W b d) ih else Nat.add ih (Nat.mul (W b d) ih)) d
theorem bitR_eq (b p : Nat) : ∀ d : Nat, bitR b p d = bitN b p d
  | 0 => rfl
  | d + 1 => by show (bif Nat.beq d p then Nat.mul (W b d) (bitR b p d) else Nat.add (bitR b p d) (Nat.mul (W b d) (bitR b p d))) = _; rw [bitR_eq b p d]; rfl
noncomputable def swapR (b d p q T : Nat) : Nat :=
  let s := Nat.mul b (Nat.sub (Nat.pow 2 q) (Nat.pow 2 p))
  let t := Nat.land (Nat.xor T (Nat.shiftRight T s)) (maskR (Nat.sub (Nat.pow 2 b) 1) b p q true false d)
  Nat.xor (Nat.xor T t) (Nat.shiftLeft t s)
theorem swapR_eq (b d p q T : Nat) : swapR b d p q T = swapN b d p q T := by unfold swapR swapN; rw [maskR_eq]
noncomputable def permR (b d : Nat) (L : List (Nat × Nat)) (T : Nat) : Nat := List.rec (motive := fun _ => Nat) T (fun s _ ih => swapR b d s.1 s.2 ih) L
theorem permR_eq (b d T : Nat) : ∀ L : List (Nat × Nat), permR b d L T = perm b d L T
  | [] => rfl
  | s :: L => by show swapR b d s.1 s.2 (permR b d L T) = _; rw [permR_eq b d T L, swapR_eq]; rfl
noncomputable def chkR (b D c q x : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun x => x) (fun q ih x => ih (bif Nat.testBit c q then Nat.div x (W b (Nat.add D q)) else Nat.mod x (W b (Nat.add D q)))) q x
theorem chkR_eq (b D c : Nat) : ∀ q x : Nat, chkR b D c q x = chk b D c q x
  | 0, _ => rfl
  | q + 1, _ => chkR_eq b D c q _
noncomputable def fldR (b d N i : Nat) : Nat := Nat.shiftRight (Nat.land N (Nat.mul (fm i) (repR b d))) (Nat.mul 16 i)
theorem fldR_eq (b d N i : Nat) : fldR b d N i = fld b d N i := by unfold fldR fld; rw [repR_eq]

/-! ## Tables -/
noncomputable def dR (m g N i : Nat) : Nat := fldR 48 m (chkR 48 m g m (Nat.mod N (W 48 (Nat.add m m)))) i
noncomputable def eR (m h N i : Nat) : Nat := fldR (Nat.mul 48 (Nat.pow 2 m)) m (permR 48 (Nat.add m m) rotT (Nat.mod N (W 48 (Nat.add m m)))) (Nat.add (Nat.mul 3 h) i)
theorem dR_eq (m g N i : Nat) : dR m g N i = dN m m g N i := by unfold dR dN; rw [fldR_eq, chkR_eq]
theorem eR_eq (m h N i : Nat) : eR m h N i = eN m m h N i := by unfold eR eN; rw [fldR_eq, permR_eq]
noncomputable def rsumR (F : Nat → Nat → Nat) (L : List Nat) : Nat := nsumR (fun N => Nat.add (F N 0) (Nat.add (F N 1) (F N 2))) L
theorem rsumR_eq {F G : Nat → Nat → Nat} (h : ∀ N i, F N i = G N i) (L : List Nat) : rsumR F L = rsum G L := by
  unfold rsumR rsum
  rw [nsumR_eq]
  apply nsum_congr
  intro N _
  show F N 0 + (F N 1 + F N 2) = G N 0 + (G N 1 + (G N 2 + 0))
  rw [h, h, h]; omega
noncomputable def leafR (m g h : Nat) (L : List Nat) : Nat :=
  Nat.sub
    (Nat.add (Nat.mul (Nat.add CC (Nat.mul 3221225472 L.length)) (Nat.mul (repR 48 m) (repR (Nat.mul 48 (Nat.pow 2 m)) m))) (rsumR (fun N i => Nat.mul (dR m g N i) (eR m h N i)) L))
    (Nat.mul 32768 (Nat.add (Nat.mul (rsumR (dR m g) L) (repR (Nat.mul 48 (Nat.pow 2 m)) m)) (Nat.mul (repR 48 m) (rsumR (eR m h) L))))
theorem leafR_eq (m g h : Nat) (L : List Nat) : leafR m g h L = leafN m m g h L := by
  unfold leafR leafN
  rw [repR_eq, repR_eq, rsumR_eq (dR_eq m g), rsumR_eq (eR_eq m h), rsumR_eq (G := fun N i => Nat.mul (dN m m g N i) (eN m m h N i)) fun N i => by rw [dR_eq, eR_eq]]
noncomputable def tabR (m g h d : Nat) (t : T (List Nat) d) : Nat :=
  Nat.rec (motive := fun d => T (List Nat) d → Nat) (fun L => leafR m g h L) (fun d ih t => Nat.add (ih (Prod.fst t)) (Nat.mul (W 48 (Nat.add (Nat.add m m) d)) (ih (Prod.snd t)))) d t
theorem tabR_eq (m g h : Nat) : ∀ (d : Nat) (t : T (List Nat) d), tabR m g h d t = tabT m m g h d t
  | 0, L => leafR_eq m g h L
  | d + 1, t => by
    show Nat.add (tabR m g h d t.1) (Nat.mul (W 48 (Nat.add (Nat.add m m) d)) (tabR m g h d t.2)) = _
    rw [tabR_eq m g h d, tabR_eq m g h d]; rfl
noncomputable def famR (C : Cert) (fam g h : Nat) : Nat := lit20 g fun g => lit20 h fun h => bif Nat.beq fam 0 then tabR 5 g h 4 (C.t false) else tabR 5 g h 4 (C.t true)
theorem famR_eq (C : Cert) (fam g h : Nat) : famR C fam g h = famN C fam g h := by
  unfold famR famN
  rw [lit20_eq, lit20_eq, lit20_eq, lit20_eq, tabR_eq, tabR_eq]
  cases fam with
  | zero => exact Bool.cond_true
  | succ n => exact Bool.cond_false
noncomputable def extR (b D x : Nat) : Nat := Nat.add x (Nat.mul (W b D) x)
noncomputable def permSR (s : Ts) (x : Nat) : Nat := permR 48 15 s.s1 (extR 48 14 (permR 48 14 s.sw x))
theorem extR_eq (b D x : Nat) : extR b D x = ext b D 1 x := rfl
theorem permSR_eq (s : Ts) (x : Nat) : permSR s x = permS s x := by unfold permSR permS; rw [permR_eq, permR_eq, extR_eq]
/-- sum over the terms with the last exchange `c` -/
noncomputable def psumR (c : Nat) (F : Ts → Nat) (L : List Ts) : Nat := List.rec (motive := fun _ => Nat) 0 (fun s _ ih => bif Nat.beq s.p c then Nat.add (F s) ih else ih) L
theorem psumR_eq (c : Nat) (F : Ts → Nat) : ∀ L : List Ts, psumR c F L = nsum (fun s => bif Nat.beq s.p c then F s else 0) L
  | [] => rfl
  | s :: L => by
    show (bif Nat.beq s.p c then Nat.add (F s) (psumR c F L) else psumR c F L) = (bif Nat.beq s.p c then F s else 0) + nsum (fun s => bif Nat.beq s.p c then F s else 0) L
    rw [psumR_eq c F L]
    cases Nat.beq s.p c
    · exact (Nat.zero_add _).symm
    · rfl
/-- The terms are sorted by the last exchange. Then this step is needed only once for all terms with the same exchange. -/
noncomputable def sortR (F : Ts → Nat) (L : List Ts) : Nat := nsumR (fun c => permR 48 16 (last c) (extR 48 15 (psumR c F L))) sixteen

/-! ## Comparison -/
theorem pack_inj (b : Nat) : ∀ (d : Nat) (F G : (Nat → Bool) → Nat), (∀ f, F f < 2 ^ b) → (∀ f, G f < 2 ^ b) → pack b d F = pack b d G → ∀ f, Low d f → F f = G f
  | 0, F, G, _, _, h, f, hf => by
    have : f = zero := funext fun n => hf n (Nat.zero_le n)
    rw [this]; exact h
  | d + 1, F, G, hF, hG, h, f, hf => by
    have a1 := pack_lt b d (fun f => F (upd f d false)) fun f => hF _
    have a2 := pack_lt b d (fun f => G (upd f d false)) fun f => hG _
    simp only [pack] at h
    have h1 := congrArg (· % W b d) h
    have h2 := congrArg (· / W b d) h
    simp only [split_mod a1, split_mod a2] at h1
    simp only [split_div a1, split_div a2] at h2
    have hl := low_drop hf
    have e : f = upd (upd f d false) d (f d) := by rw [upd_upd, upd_self]
    rw [e]
    cases f d
    · exact pack_inj b d _ _ (fun f => hF _) (fun f => hG _) h1 _ hl
    · exact pack_inj b d _ _ (fun f => hF _) (fun f => hG _) h2 _ hl
/-- every digit of `x` is at least the digit of `y`; all digits are smaller than `2 ^ b`, and there is room for one more bit -/
noncomputable def geR (b d x y : Nat) : Bool :=
  Nat.beq (Nat.land (Nat.sub (Nat.add x (Nat.mul (Nat.pow 2 b) (repR (Nat.add b 1) d))) y) (Nat.mul (Nat.pow 2 b) (repR (Nat.add b 1) d))) (Nat.mul (Nat.pow 2 b) (repR (Nat.add b 1) d))
theorem geR_pack (b d : Nat) (F G : (Nat → Bool) → Nat) (hF : ∀ f, F f < 2 ^ b) (hG : ∀ f, G f < 2 ^ b) (h : geR b d (pack (b + 1) d F) (pack (b + 1) d G) = true) : ∀ f, Low d f → G f ≤ F f := by
  have hH : pack (b + 1) d (fun _ => 2 ^ b) = 2 ^ b * repR (b + 1) d := by rw [pack_const, repR_eq]
  have e1 : pack (b + 1) d F + pack (b + 1) d (fun _ => 2 ^ b) = pack (b + 1) d (fun f => F f + 2 ^ b - G f) + pack (b + 1) d G := by
    rw [← pack_add, ← pack_add]
    exact pack_congr fun f _ => by have := hG f; omega
  have hp : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by rw [Nat.pow_succ]; omega
  have h' := Nat.eq_of_beq_eq_true h
  have h2 : Nat.land (pack (b + 1) d F + 2 ^ b * repR (b + 1) d - pack (b + 1) d G) (2 ^ b * repR (b + 1) d) = 2 ^ b * repR (b + 1) d := h'
  rw [← hH, e1, Nat.add_sub_cancel, pack_land (b + 1) d _ _ (fun f => by have := hF f; omega) (fun f => by have := hF f; omega)] at h2
  intro f hf
  have hb : 0 < 2 ^ b := Nat.pow_pos (by decide)
  have h3 := pack_inj (b + 1) d _ _ (fun f => Nat.lt_of_le_of_lt (Nat.and_le_right (n := F f + 2 ^ b - G f)) (by omega)) (fun _ => by omega) h2 f hf
  have h4 : 2 ^ b ≤ F f + 2 ^ b - G f := by
    have h5 : (F f + 2 ^ b - G f) &&& 2 ^ b = 2 ^ b := h3
    have := Nat.and_le_left (n := F f + 2 ^ b - G f) (m := 2 ^ b)
    omega
  have := hG f
  omega
end BookCrossing.OnePage
