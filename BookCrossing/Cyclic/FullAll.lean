import BookCrossing.Cyclic.FullRow
/-! From the tests of the rows to all pairs of types, and the bounds for lists of types. -/
namespace BookCrossing.Cyclic
open BookCrossing BookCrossing.Check
open BookCrossing.Num (pack pack_congr Local ones okN sumN)
namespace FC

/-! ### Exchanges of pages -/
theorem swA_tr (x : Nat) : swA x = tr 1 x := match x with | 0 | 1 => rfl | _ + 2 => rfl
theorem swB_tr (x : Nat) : swB x = tr 1 (tr 2 (tr 1 x)) := match x with | 0 | 1 | 2 => rfl | _ + 3 => rfl
theorem tr1_tr1 (x : Nat) : tr 1 (tr 1 x) = x := match x with | 0 | 1 => rfl | _ + 2 => rfl
theorem tr2_word (x : Nat) : tr 2 x = tr 1 (tr 2 (tr 1 (tr 2 (tr 1 x)))) := match x with | 0 | 1 | 2 => rfl | _ + 3 => rfl
theorem tr12_word (x : Nat) : tr 1 (tr 2 x) = tr 2 (tr 1 (tr 2 (tr 1 x))) := match x with | 0 | 1 | 2 => rfl | _ + 3 => rfl
theorem tr212_word (x : Nat) : tr 2 (tr 1 (tr 2 x)) = tr 1 (tr 2 (tr 1 x)) := match x with | 0 | 1 | 2 => rfl | _ + 3 => rfl
theorem tr1212_word (x : Nat) : tr 1 (tr 2 (tr 1 (tr 2 x))) = tr 2 (tr 1 x) := match x with | 0 | 1 | 2 => rfl | _ + 3 => rfl
theorem tr21212_word (x : Nat) : tr 2 (tr 1 (tr 2 (tr 1 (tr 2 x)))) = tr 1 x := match x with | 0 | 1 | 2 => rfl | _ + 3 => rfl

variable {C : FC}
theorem P0_six (d : Nat) (f f' : Nat → Nat) : C.P0 d f f' = C.e0 d f f' + (C.e0 d (fun i => tr 1 (f i)) (fun i => tr 1 (f' i)) + (C.e0 d (fun i => tr 2 (tr 1 (f i))) (fun i => tr 2 (tr 1 (f' i)))
    + (C.e0 d (fun i => tr 1 (tr 2 (tr 1 (f i)))) (fun i => tr 1 (tr 2 (tr 1 (f' i)))) + (C.e0 d (fun i => tr 2 (tr 1 (tr 2 (tr 1 (f i))))) (fun i => tr 2 (tr 1 (tr 2 (tr 1 (f' i)))))
    + C.e0 d (fun i => tr 1 (tr 2 (tr 1 (tr 2 (tr 1 (f i)))))) (fun i => tr 1 (tr 2 (tr 1 (tr 2 (tr 1 (f' i))))))))))  := rfl
theorem e0_word (d : Nat) (f f' : Nat → Nat) (w w' : Nat → Nat) (h : ∀ x, w x = w' x) : C.e0 d (fun i => w (f i)) (fun i => w (f' i)) = C.e0 d (fun i => w' (f i)) (fun i => w' (f' i)) := by
  have e : w = w' := funext h
  rw [e]
theorem P0_tr1 (d : Nat) (f f' : Nat → Nat) : C.P0 d (fun i => tr 1 (f i)) (fun i => tr 1 (f' i)) = C.P0 d f f' := by
  have h1 : C.e0 d (fun i => tr 1 (tr 1 (f i))) (fun i => tr 1 (tr 1 (f' i))) = C.e0 d f f' := e0_word (C := C) d f f' (fun x => tr 1 (tr 1 x)) (fun x => x) tr1_tr1
  have h2 := e0_word (C := C) d f f' (fun x => tr 2 (tr 1 (tr 1 x))) (fun x => tr 1 (tr 2 (tr 1 (tr 2 (tr 1 x))))) fun x => by
    show tr 2 (tr 1 (tr 1 x)) = _; rw [tr1_tr1]; exact tr2_word x
  have h3 := e0_word (C := C) d f f' (fun x => tr 1 (tr 2 (tr 1 (tr 1 x)))) (fun x => tr 2 (tr 1 (tr 2 (tr 1 x)))) fun x => by
    show tr 1 (tr 2 (tr 1 (tr 1 x))) = _; rw [tr1_tr1]; exact tr12_word x
  have h4 := e0_word (C := C) d f f' (fun x => tr 2 (tr 1 (tr 2 (tr 1 (tr 1 x))))) (fun x => tr 1 (tr 2 (tr 1 x))) fun x => by
    show tr 2 (tr 1 (tr 2 (tr 1 (tr 1 x)))) = _; rw [tr1_tr1]; exact tr212_word x
  have h5 := e0_word (C := C) d f f' (fun x => tr 1 (tr 2 (tr 1 (tr 2 (tr 1 (tr 1 x)))))) (fun x => tr 2 (tr 1 x)) fun x => by
    show tr 1 (tr 2 (tr 1 (tr 2 (tr 1 (tr 1 x))))) = _; rw [tr1_tr1]; exact tr1212_word x
  rw [P0_six, P0_six]
  rw [h1, h2, h3, h4, h5]; omega
theorem P0_tr2 (d : Nat) (f f' : Nat → Nat) : C.P0 d (fun i => tr 2 (f i)) (fun i => tr 2 (f' i)) = C.P0 d f f' := by
  have h0 := e0_word (C := C) d f f' (fun x => tr 2 x) (fun x => tr 1 (tr 2 (tr 1 (tr 2 (tr 1 x))))) tr2_word
  have h1 := e0_word (C := C) d f f' (fun x => tr 1 (tr 2 x)) (fun x => tr 2 (tr 1 (tr 2 (tr 1 x)))) tr12_word
  have h2 := e0_word (C := C) d f f' (fun x => tr 2 (tr 1 (tr 2 x))) (fun x => tr 1 (tr 2 (tr 1 x))) tr212_word
  have h3 := e0_word (C := C) d f f' (fun x => tr 1 (tr 2 (tr 1 (tr 2 x)))) (fun x => tr 2 (tr 1 x)) tr1212_word
  have h4 := e0_word (C := C) d f f' (fun x => tr 2 (tr 1 (tr 2 (tr 1 (tr 2 x))))) (fun x => tr 1 x) tr21212_word
  have h5 : C.e0 d (fun i => tr 1 (tr 2 (tr 1 (tr 2 (tr 1 (tr 2 (f i))))))) (fun i => tr 1 (tr 2 (tr 1 (tr 2 (tr 1 (tr 2 (f' i))))))) = C.e0 d f f' := e0_word (C := C) d f f' (fun x => tr 1 (tr 2 (tr 1 (tr 2 (tr 1 (tr 2 x)))))) (fun x => x) fun x => by
    show tr 1 (tr 2 (tr 1 (tr 2 (tr 1 (tr 2 x))))) = x; rw [tr21212_word, tr1_tr1]
  rw [P0_six, P0_six]
  rw [h0, h1, h2, h3, h4, h5]; omega
theorem P0_swA (d : Nat) (f f' : Nat → Nat) : C.P0 d (fun i => swA (f i)) (fun i => swA (f' i)) = C.P0 d f f' := by
  simp only [swA_tr]; exact P0_tr1 d f f'
theorem P0_swB (d : Nat) (f f' : Nat → Nat) : C.P0 d (fun i => swB (f i)) (fun i => swB (f' i)) = C.P0 d f f' := by
  simp only [swB_tr]
  rw [P0_tr1 d (fun i => tr 2 (tr 1 (f i))) (fun i => tr 2 (tr 1 (f' i))), P0_tr2 d (fun i => tr 1 (f i)) (fun i => tr 1 (f' i)), P0_tr1]

/-! ### The form on types -/
/-- one term of the form for the gaps `g` and `h` -/
def eg (C : FC) (g h : Nat) (f f' : Nat → Nat) : Int := lsum (fun x : (Nat → Nat) × Nat => ((C.val x.1 (x.2 + g) f : Int) - C.o) * ((C.val x.1 (x.2 + h) f' : Int) - C.o)) C.idx
def ng (C : FC) (g h : Nat) : List Nat → (Nat → Nat) → (Nat → Nat) → Int
  | [], f, f' => eg C g h f f'
  | q :: qs, f, f' => eg C g h f f' + ng C g h qs (fun i => tr q (f i)) fun i => tr q (f' i)
def P (C : FC) (x y : Ty C.m) : Int := ng C x.g y.g path (rel x) (rel y)
theorem lsum_idx (F : (Nat → Nat) × Nat → Int) : lsum F C.idx = lsum (fun φ => isum C.m fun t => F (φ, t)) C.fam := by
  unfold idx; rw [lsum_flatMap]
  apply lsum_ext; intro φ; rw [lsum_map, lsum_range]
theorem val_mod (φ : Nat → Nat) (g : Nat) (f : Nat → Nat) : C.val φ (g % C.m) f = C.val φ g f := by unfold val; rw [Nat.mod_mod]
theorem eg_eq {g h : Nat} (hg : g < C.m) (f f' : Nat → Nat) : eg C g h f f' = C.e0 (if g ≤ h then h - g else h + C.m - g) f f' := by
  unfold eg e0
  rw [lsum_idx, lsum_idx]
  apply lsum_ext; intro φ
  have h1 := isum_rot hg fun u => ((C.val φ u f : Int) - C.o) * ((C.val φ (u + (if g ≤ h then h - g else h + C.m - g)) f' : Int) - C.o)
  rw [← h1]
  apply isum_congr; intro t _
  show ((C.val φ (t + g) f : Int) - C.o) * ((C.val φ (t + h) f' : Int) - C.o) = _
  rw [val_mod, ← val_mod φ (t + h), rot_index (h := h) hg, val_mod]
theorem ng_eq {g h : Nat} (hg : g < C.m) : ∀ (qs : List Nat) (f f' : Nat → Nat), ng C g h qs f f' = C.np (if g ≤ h then h - g else h + C.m - g) qs f f'
  | [], f, f' => eg_eq hg f f'
  | q :: qs, f, f' => by simp only [ng, np]; rw [eg_eq hg, ng_eq hg qs]
theorem P_eq (x y : Ty C.m) : P C x y = C.P0 (dist x y) (rel x) (rel y) := ng_eq x.g.isLt path _ _
theorem ng_symm (g h : Nat) : ∀ (qs : List Nat) (f f' : Nat → Nat), ng C g h qs f f' = ng C h g qs f' f := by
  have key : ∀ f f' : Nat → Nat, eg C g h f f' = eg C h g f' f := fun f f' => lsum_ext (fun x => Int.mul_comm _ _) _
  intro qs
  induction qs with
  | nil => exact key
  | cons q qs ih => intro f f'; simp only [ng]; rw [key f f', ih]
theorem P_symm (x y : Ty C.m) : P C x y = P C y x := ng_symm _ _ _ _ _
theorem dsum_ng (T : List (Ty C.m)) : ∀ (qs : List Nat) (w : Nat → Nat), 0 ≤ dsum (fun x y : Ty C.m => ng C x.g y.g qs (fun i => w (rel x i)) (fun i => w (rel y i))) T := by
  have key : ∀ w : Nat → Nat, 0 ≤ dsum (fun x y : Ty C.m => eg C x.g y.g (fun i => w (rel x i)) (fun i => w (rel y i))) T := by
    intro w
    refine CC.dsum_lsum (fun (a : (Nat → Nat) × Nat) (x y : Ty C.m) => ((C.val a.1 (a.2 + x.g) (fun i => w (rel x i)) : Int) - C.o) * ((C.val a.1 (a.2 + y.g) (fun i => w (rel y i)) : Int) - C.o)) T C.idx fun a _ => ?_
    have h := dsum_sq 1 (fun x : Ty C.m => (C.val a.1 (a.2 + x.g) (fun i => w (rel x i)) : Int) - C.o) T
    simpa using h
  intro qs
  induction qs with
  | nil => exact key
  | cons q qs ih =>
    intro w
    show 0 ≤ dsum (fun x y : Ty C.m => eg C x.g y.g (fun i => w (rel x i)) (fun i => w (rel y i)) + ng C x.g y.g qs (fun i => tr q (w (rel x i))) (fun i => tr q (w (rel y i)))) T
    rw [dsum_add (fun x y : Ty C.m => eg C x.g y.g (fun i => w (rel x i)) (fun i => w (rel y i)))]
    exact Int.add_nonneg (key w) (ih fun x => tr q (w x))
theorem dsum_P (T : List (Ty C.m)) : 0 ≤ dsum (P C) T := dsum_ng T path fun x => x

/-! ### All page functions -/
/-- the table of the bounds for the diagonal does not change if pages are exchanged -/
theorem qv_tr (h : C.Cap) {q : Nat} (hq : 0 < q) (hq3 : q < 3) (hs : Nat.beq (swp C.b C.m q C.qp) C.qp = true) (f : Nat → Nat) (hf : ∀ i, i < C.m → f i < 3) : C.qv (fun i => tr q (f i)) = C.qv f := by
  have hl : ∀ f, C.qv f < 2 ^ C.b := fun f => Nat.lt_of_lt_of_le (qv_lt f) (Nat.pow_le_pow_right (by decide) h.wb)
  have h1 := Nat.eq_of_beq_eq_true hs
  rw [qp_eq h, swp_eq C.b hq hq3 _ qv_local hl] at h1
  have h2 := dig_pack C.b C.m (fun f => C.qv fun i => tr q (f i)) (local_tr q qv_local) (fun f => hl _) f hf
  rw [h1, dig_pack C.b C.m _ qv_local hl f hf] at h2
  exact h2.symm
/-- what has to be shown for a page function that belongs to no cluster -/
def Row (C : FC) (d : Nat) (f : Nat → Nat) : Prop := (∀ s, s ∈ C.sup → ∀ f' : Nat → Nat, (∀ i, i < C.m → f' i < 3) → C.IneqF d f f' 0 s) ∧ (d = 0 → C.DiagF f 0)
theorem row_swA (h : C.Cap) (h1 : Nat.beq (swp C.b C.m 1 C.qp) C.qp = true) {d : Nat} {f : Nat → Nat} (hf : ∀ i, i < C.m → f i < 3) (hr : Row C d fun i => swA (f i)) : Row C d f := by
  have e : ∀ f : Nat → Nat, (∀ i, i < C.m → f i < 3) → C.qv (fun i => swA (f i)) = C.qv f := fun f hf => by simp only [swA_tr]; exact qv_tr h (by decide) (by decide) h1 f hf
  refine ⟨fun s hs f' hf' => ?_, fun hd => ?_⟩
  · have := hr.1 s hs (fun i => swA (f' i)) fun i hi => swA_lt (hf' i hi)
    unfold IneqF at this ⊢
    rw [P0_swA, e f hf, e f' hf', crel_perm d swA swA_inj hf hf'] at this; exact this
  · have := hr.2 hd
    unfold DiagF at this ⊢
    rw [P0_swA, e f hf] at this; exact this
theorem row_swB (h : C.Cap) (h1 : Nat.beq (swp C.b C.m 1 C.qp) C.qp = true) (h2 : Nat.beq (swp C.b C.m 2 C.qp) C.qp = true) {d : Nat} {f : Nat → Nat} (hf : ∀ i, i < C.m → f i < 3) (hr : Row C d fun i => swB (f i)) : Row C d f := by
  have e : ∀ f : Nat → Nat, (∀ i, i < C.m → f i < 3) → C.qv (fun i => swB (f i)) = C.qv f := fun f hf => by
    simp only [swB_tr]
    have a1 : ∀ i, i < C.m → tr 1 (f i) < 3 := fun i hi => tr_lt (by decide) (hf i hi)
    have a2 : ∀ i, i < C.m → tr 2 (tr 1 (f i)) < 3 := fun i hi => tr_lt (by decide) (a1 i hi)
    rw [qv_tr h (by decide) (by decide) h1 (fun i => tr 2 (tr 1 (f i))) a2, qv_tr h (by decide) (by decide) h2 (fun i => tr 1 (f i)) a1, qv_tr h (by decide) (by decide) h1 f hf]
  refine ⟨fun s hs f' hf' => ?_, fun hd => ?_⟩
  · have := hr.1 s hs (fun i => swB (f' i)) fun i hi => swB_lt (hf' i hi)
    unfold IneqF at this ⊢
    rw [P0_swB, e f hf, e f' hf', crel_perm d swB swB_inj hf hf'] at this; exact this
  · have := hr.2 hd
    unfold DiagF at this ⊢
    rw [P0_swB, e f hf] at this; exact this

/-- the list of the types of clusters is closed under permutations of the pages -/
def closedO (C : FC) : Bool := C.opt.all fun e => and (C.opt.any fun j => Nat.beq j.c (code C.m fun i => swA (uncode e.c i))) (C.opt.any fun j => Nat.beq j.c (code C.m fun i => swB (uncode e.c i)))
theorem closedO_sound (h : closedO C = true) {f : Nat → Nat} (hf : ∀ i, i < C.m → f i < 3) :
    (code C.m (fun i => swA (f i)) ∈ C.opt.map Opt.c → code C.m f ∈ C.opt.map Opt.c) ∧ (code C.m (fun i => swB (f i)) ∈ C.opt.map Opt.c → code C.m f ∈ C.opt.map Opt.c) := by
  unfold closedO at h
  rw [List.all_eq_true] at h
  have mem : ∀ {c : Nat}, (C.opt.any fun j => Nat.beq j.c c) = true → c ∈ C.opt.map Opt.c := by
    intro c h; rw [List.any_eq_true] at h
    obtain ⟨j, h1, h2⟩ := h
    exact List.mem_map.mpr ⟨j, h1, Nat.eq_of_beq_eq_true h2⟩
  constructor
  · intro hm
    obtain ⟨e, h1, h2⟩ := List.mem_map.mp hm
    have h3 := h e h1
    rw [Bool.and_eq_true] at h3
    have h4 := mem h3.1
    have e1 : code C.m (fun i => swA (uncode e.c i)) = code C.m f := code_congr fun i hi => by
      rw [h2, uncode_code (f := fun i => swA (f i)) (fun i hi => swA_lt (hf i hi)) i hi]; exact swA_swA (hf i hi)
    rw [e1] at h4; exact h4
  · intro hm
    obtain ⟨e, h1, h2⟩ := List.mem_map.mp hm
    have h3 := h e h1
    rw [Bool.and_eq_true] at h3
    have h4 := mem h3.2
    have e1 : code C.m (fun i => swB (uncode e.c i)) = code C.m f := code_congr fun i hi => by
      rw [h2, uncode_code (f := fun i => swB (f i)) (fun i hi => swB_lt (hf i hi)) i hi]; exact swB_swB (hf i hi)
    rw [e1] at h4; exact h4
end FC
end BookCrossing.Cyclic
