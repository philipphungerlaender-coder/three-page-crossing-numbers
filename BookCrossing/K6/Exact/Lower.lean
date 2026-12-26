import BookCrossing.K6.Exact.Sym
import BookCrossing.K6.Exact.Order
/-! The lower bound, provided that the two searches are successful. -/
namespace BookCrossing.K6.Exact
open BookCrossing BookCrossing.Check BookCrossing.Cyclic

/-! ### The list of the second search -/
/-- `Bef` as a test -/
def befb (t s : Nat) : Bool := Nat.beq (gap t) (gap s) && Nat.blt (ordc (cd t) (cd s)) (ordc (cd s) (cd t))
/-- the first three elements cannot be ordered -/
def cyc3 : List Nat → Bool
  | a :: b :: c :: _ => befb a b && (befb b c && befb c a)
  | _ => false
theorem befb_sound {t s : Nat} (h : befb t s = true) : Bef t s := by
  unfold befb at h
  rw [Bool.and_eq_true, blt_eq] at h
  exact ⟨beq_true h.1, of_decide_eq_true h.2⟩
theorem cyc3_sound : ∀ {P : List Nat}, cyc3 P = true → Cyc P
  | a :: b :: c :: L, h => by
    simp only [cyc3, Bool.and_eq_true] at h
    exact ⟨a, b, c, by simp, by simp, by simp, befb_sound h.1, befb_sound h.2.1, befb_sound h.2.2⟩
  | [], h => absurd h (by decide)
  | [_], h => absurd h (by simp [cyc3])
  | [_, _], h => absurd h (by simp [cyc3])
theorem cyc_LV : (LV.all fun P => Nat.ble 6 P.2.length || cyc3 P.2) = true := by decide +kernel

/-- the ranges of the list that are treated together, starting with the index `a` -/
def Ranges (L : List (Nat × List Nat)) : Nat → List Nat → Prop
  | a, [] => L.length ≤ a
  | a, n :: N => range2 L a n = true ∧ Ranges L (a + n) N
theorem ranges_sound {L : List (Nat × List Nat)} : ∀ (N : List Nat) (a : Nat), Ranges L a N → ∀ P, P ∈ L.drop a → start2 P.2 = true
  | [], a, h, P, hP => by
    have h : L.length ≤ a := h
    rw [List.drop_eq_nil_of_le h] at hP; exact absurd hP (by simp)
  | n :: N, a, ⟨h1, h2⟩, P, hP => by
    rw [← List.take_append_drop n (L.drop a), List.mem_append, List.drop_drop] at hP
    rcases hP with hP | hP
    · exact List.all_eq_true.mp h1 P hP
    · exact ranges_sound N (a + n) h2 P hP
theorem good_LV {N : List Nat} (h : Ranges LV 0 N) : ∀ P, P ∈ LV.map Prod.snd → Rng P → P.length ≤ 17 → en P = -1 → Good2 P := by
  intro P hP hr _ he
  obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hP
  refine start2_sound (ranges_sound N 0 h Q hQ) hr he fun hl => ?_
  have h1 := List.all_eq_true.mp cyc_LV Q hQ
  rw [Bool.or_eq_true] at h1
  rcases h1 with h1 | h1
  · have := ble_true h1; omega
  · exact cyc3_sound h1

/-! ### Drawings -/
theorem lsum_lt {ι : Type} {F G : ι → Int} : ∀ {L : List ι}, (∀ a, a ∈ L → F a ≤ G a) → (∃ a, a ∈ L ∧ F a < G a) → lsum F L < lsum G L
  | [], _, h => by obtain ⟨a, ha, _⟩ := h; exact absurd ha (by simp)
  | a :: L, h, ⟨b, hb, h1⟩ => by
    have h2 : lsum F L ≤ lsum G L := lsum_mono fun b hb => h b (by simp [hb])
    have h3 := h a (by simp)
    show F a + lsum F L < G a + lsum G L
    rcases List.mem_cons.mp hb with e | e
    · rw [e] at h1; omega
    · have := lsum_lt (L := L) (fun b hb => h b (by simp [hb])) ⟨b, e, h1⟩; omega
theorem pairs_lt {ι : Type} {F G : ι → ι → Int} : ∀ {L : List ι}, L.Nodup → (∀ a b, a ≠ b → F a b ≤ G a b) → (∀ a b, a ≠ b → F a b = F b a) → (∀ a b, a ≠ b → G a b = G b a) →
    (∃ a b, a ∈ L ∧ b ∈ L ∧ a ≠ b ∧ F a b < G a b) → pairs F L < pairs G L
  | [], _, _, _, _, h => by obtain ⟨a, _, ha, _⟩ := h; exact absurd ha (by simp)
  | x :: L, hn, hle, sF, sG, ⟨a, b, ha, hb, hab, hlt⟩ => by
    rw [List.nodup_cons] at hn
    have ne : ∀ y, y ∈ L → x ≠ y := fun y hy e => hn.1 (by rw [e]; exact hy)
    have h1 : lsum (F x) L ≤ lsum (G x) L := lsum_mono fun y hy => hle x y (ne y hy)
    have h2 : pairs F L ≤ pairs G L := pairs_mono (R := fun a b => a ≠ b) hle L hn.2
    show lsum (F x) L + pairs F L < lsum (G x) L + pairs G L
    rcases List.mem_cons.mp ha with e | ha
    · rcases List.mem_cons.mp hb with e' | hb
      · exact absurd (e.trans e'.symm) hab
      · have := lsum_lt (L := L) (F := F x) (G := G x) (fun y hy => hle x y (ne y hy)) ⟨b, hb, by rw [← e]; exact hlt⟩; omega
    · rcases List.mem_cons.mp hb with e' | hb
      · have := lsum_lt (L := L) (F := F x) (G := G x) (fun y hy => hle x y (ne y hy)) ⟨a, ha, by rw [← e', sF b a hab.symm, sG b a hab.symm]; exact hlt⟩; omega
      · have := pairs_lt (L := L) hn.2 hle sF sG ⟨a, b, ha, hb, hab, hlt⟩; omega

/-- least energy plus 1 of the types of a drawing -/
def lo' (n : Nat) : Nat := if n = 4 ∨ n = 5 then 1 else lo n
/-- A drawing has at least `n (n - 3) / 2 + lo' n - 1` crossings. -/
theorem lower_drawing (H : ∀ (n : Nat) (T : List Nat), T.length = n → Rng T → Claim T) {n : Nat} (hn : 1 ≤ n) (D : BookDrawing 6 n 3) :
    (n : Int) * (n - 3) + 2 * (lo' n : Int) ≤ 2 * (crossings D : Int) + 2 := by
  obtain ⟨ty, κ, k0, k1, k2⟩ := exists_types_order (by decide) n D
  let T : List Nat := (List.finRange n).map fun p => idx (ty p)
  have hl : T.length = n := by simp [T]
  have hr : Rng T := by
    intro t ht
    obtain ⟨p, _, h2⟩ := List.mem_map.mp ht
    rw [← h2]; exact idx_lt _
  have hc := en_cost T
  rw [hl] at hc
  have e1 : pairs (fun x y => (Exact.D x y : Int)) T = pairs (fun p q => (Ty.co (ty p) (ty q) : Int)) (List.finRange n) := by
    show pairs _ ((List.finRange n).map fun p => idx (ty p)) = _
    rw [pairs_map]
    have : (fun p q => (Exact.D (idx (ty p)) (idx (ty q)) : Int)) = fun p q => (Ty.co (ty p) (ty q) : Int) := by funext p q; rw [D_idx]
    exact congrArg (fun F => pairs F (List.finRange n)) this
  have e2 := crossings_eq_pairs D
  have hle : ∀ p q : Fin n, p ≠ q → (Ty.co (ty p) (ty q) : Int) ≤ (cr D p q : Int) := fun p q h => Int.ofNat_le.mpr (k1 p q h)
  have h1 : pairs (fun x y => (Exact.D x y : Int)) T ≤ (crossings D : Int) := by
    rw [e1, e2]; exact pairs_mono (R := fun a b => a ≠ b) hle _ (List.nodup_finRange n)
  have h0 : T ≠ [] := fun h => by rw [h] at hl; simp at hl; omega
  have hm := H n T hl hr
  have hlo := hm.lo h0
  rw [hl] at hlo
  unfold lo'
  split
  · next h45 =>
    -- four or five vertices: sets with energy -1 cannot be ordered
    by_cases h2 : 0 ≤ en T
    · omega
    · have hcyc : Cyc T := by
        rcases hm with ⟨_, h3⟩ | h3 | ⟨h3, _⟩
        · exact h3.2 (by omega) (by omega)
        · omega
        · omega
      have hge : -1 ≤ en T := hm.ge
      have step : ∀ p q, Bef (idx (ty p)) (idx (ty q)) → κ p < κ q ∨ (p ≠ q ∧ Ty.co (ty p) (ty q) < cr D p q) := by
        intro p q ⟨h3, h4⟩
        rw [gap_idx, gap_idx] at h3
        have hg : (ty p).g = (ty q).g := Fin.ext h3
        have hne : p ≠ q := fun h => by rw [h] at h4; exact absurd h4 (Nat.lt_irrefl _)
        rcases Nat.lt_trichotomy (κ p) (κ q) with h | h | h
        · exact .inl h
        · exact absurd (k0 _ _ h) hne
        · refine .inr ⟨hne, ?_⟩
          rw [cr_symm D hne, k2 q p hg.symm h, ordc_idx (ty q) (ty p) hg.symm, ← D_idx]
          refine Nat.lt_of_le_of_lt ?_ h4
          have h5 := (ty p).g.isLt
          unfold Exact.D cst
          rw [ite_eq_left (by rw [gap_idx, gap_idx]; omega)]
          exact Nat.min_le_left _ _
      have strict : ∃ p q, p ∈ List.finRange n ∧ q ∈ List.finRange n ∧ p ≠ q ∧ (Ty.co (ty p) (ty q) : Int) < (cr D p q : Int) := by
        obtain ⟨a, b, c, ha, hb, hc, x, y, z⟩ := hcyc
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp ha
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp hb
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hc
        rcases step p q x with x | ⟨x, x'⟩
        · rcases step q r y with y | ⟨y, y'⟩
          · rcases step r p z with z | ⟨z, z'⟩
            · omega
            · exact ⟨r, p, List.mem_finRange _, List.mem_finRange _, z, Int.ofNat_lt.mpr z'⟩
          · exact ⟨q, r, List.mem_finRange _, List.mem_finRange _, y, Int.ofNat_lt.mpr y'⟩
        · exact ⟨p, q, List.mem_finRange _, List.mem_finRange _, x, Int.ofNat_lt.mpr x'⟩
      have h3 : pairs (fun x y => (Exact.D x y : Int)) T < (crossings D : Int) := by
        rw [e1, e2]
        exact pairs_lt (List.nodup_finRange n) hle (fun p q _ => by rw [Ty.co_symm]) (fun p q h => by rw [cr_symm D h]) strict
      omega
  · omega
end BookCrossing.K6.Exact
