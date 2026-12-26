import BookCrossing.Stable.Zero0
import BookCrossing.Stable.Zero1
import BookCrossing.Stable.Zero2
import BookCrossing.Stable.Zero3
import BookCrossing.Stable.Zero4
import BookCrossing.Stable.Wit
/-!
# All patterns that are not in `D3` or `D4` are rare
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

/-- the vertex at the position `p` of the cyclic order number `k` -/
def iv : Nat → List Nat
  | 0 => [0, 1, 2, 3, 4, 5, 6]
  | 1 => [0, 1, 3, 2, 4, 5, 6]
  | 2 => [0, 1, 3, 4, 2, 5, 6]
  | 3 => [0, 1, 3, 4, 5, 2, 6]
  | _ => [0, 3, 1, 4, 2, 5, 6]
theorem iv_can {k u : Nat} (hk : k < 5) (hu : u < 7) : ent (iv k) (can k u) = u := by
  have h : ∀ k, k < 5 → ∀ u, u < 7 → ent (iv k) (can k u) = u := by decide +kernel
  exact h k hk u hu
theorem can_iv {k p : Nat} (hk : k < 5) (hp : p < 7) : ent (iv k) p < 7 ∧ can k (ent (iv k) p) = p := by
  have h : ∀ k, k < 5 → ∀ p, p < 7 → ent (iv k) p < 7 ∧ can k (ent (iv k) p) = p := by decide +kernel
  exact h k hk p hp
/-- the positions as a function of the positions in the cyclic order number `k` -/
def phi (k : Nat) (C : Cf) (p : Nat) : Nat := zz C.x C.y (ent (iv k) p)
theorem phi_cyc {k : Nat} (hk : k < 5) {C : Cf} (h : Same (zz C.x C.y) (can k)) (u v w : Nat) (hu : u < 7) (hv : v < 7) (hw : w < 7) : cyc (phi k C u) (phi k C v) (phi k C w) = cyc u v w := by
  have a := can_iv hk hu
  have b := can_iv hk hv
  have c := can_iv hk hw
  unfold phi
  rw [h _ _ _ a.1 b.1 c.1, a.2, b.2, c.2]
theorem phi_can {k u : Nat} (hk : k < 5) (C : Cf) (hu : u < 7) : zz C.x C.y u = phi k C (can k u) := by
  unfold phi; rw [iv_can hk hu]
theorem pat_dist {k : Nat} (hk : k < 5) {C : Cf} (h : Same (zz C.x C.y) (can k)) : Dist C := by
  have i := h.inj (can_inj hk)
  exact ⟨⟨i 0 1 (by decide) (by decide) (by decide), i 0 2 (by decide) (by decide) (by decide), i 1 2 (by decide) (by decide) (by decide)⟩,
    ⟨i 3 4 (by decide) (by decide) (by decide), i 3 5 (by decide) (by decide) (by decide), i 4 5 (by decide) (by decide) (by decide)⟩,
    i 3 6 (by decide) (by decide) (by decide), i 4 6 (by decide) (by decide) (by decide), i 5 6 (by decide) (by decide) (by decide)⟩
theorem three_cases {i : Nat} (h : i = 0 ∨ i = 1 ∨ i = 2) : i < 3 := by omega
theorem four_cases {j : Nat} (h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) : j < 4 := by omega
/-- the sum `H` of a drawing with the pattern `k, I` -/
theorem H_pat {k I : Nat} (hk : k < 5) {C : Cf} (h : cpat k I C) : H C.x C.y C.c 0 1 2 0 1 2 3 = H (ent (wa k)) (ent (wb k)) (cf (up I)) 0 1 2 0 1 2 3 := by
  have c := fun {u} hu => can_lt (u := u) hk hu
  have e := fun {u} hu => phi_can (u := u) hk C hu
  have h1 := H_cyc (fun p => p < 7) (phi k C) (phi_cyc hk h.1) (ent (wa k)) (ent (wb k)) C.c C.x C.y 0 1 2 0 1 2 3
    (c (u := 0) (by decide)) (c (u := 1) (by decide)) (c (u := 2) (by decide)) (c (u := 3) (by decide)) (c (u := 4) (by decide)) (c (u := 5) (by decide)) (c (u := 6) (by decide))
    (e (u := 0) (by decide)) (e (u := 1) (by decide)) (e (u := 2) (by decide)) (e (u := 3) (by decide)) (e (u := 4) (by decide)) (e (u := 5) (by decide)) (e (u := 6) (by decide))
  rw [h1]
  exact H_pages _ _ _ _ _ _ _ _ _ _ _ fun i j hi hj => h.2 i j (three_cases hi) (four_cases hj)

/-! ## Patterns outside of the lists -/
theorem lengths : (five.all fun k => (down 81).all fun pr => Nat.ble (all4 k pr).length 100000) = true := by decide +kernel
theorem mem_down_of : ∀ {d i : Nat}, i < d → i ∈ down d
  | 0, _, h => by omega
  | d + 1, i, h => by
    by_cases e : i = d
    · rw [e]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_down_of (by omega))
theorem mem_five {k : Nat} (h : k < 5) : k ∈ five := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  simpa [five] using this
theorem bcd {b c d : Nat} (hb : b < 3) (hc : c < 3) (hd : d < 3) (h : nrm [b, c, d] = true) : (b = 0 ∧ c = 0 ∧ d = 0) ∨ (b = 0 ∧ c = 0 ∧ d = 1) ∨ (b = 0 ∧ c = 1 ∧ d = 0) ∨ (b = 0 ∧ c = 1 ∧ d = 1) ∨ (b = 0 ∧ c = 1 ∧ d = 2) ∨ (b = 1 ∧ c = 0 ∧ d = 0) ∨ (b = 1 ∧ c = 0 ∧ d = 1) ∨ (b = 1 ∧ c = 0 ∧ d = 2) ∨ (b = 1 ∧ c = 1 ∧ d = 0) ∨ (b = 1 ∧ c = 1 ∧ d = 1) ∨ (b = 1 ∧ c = 1 ∧ d = 2) ∨ (b = 1 ∧ c = 2 ∧ d = 0) ∨ (b = 1 ∧ c = 2 ∧ d = 1) ∨ (b = 1 ∧ c = 2 ∧ d = 2) := by
  have k : (three.all fun b => three.all fun c => three.all fun d => !nrm [b, c, d] || [[0, 0, 0], [0, 0, 1], [0, 1, 0], [0, 1, 1], [0, 1, 2], [1, 0, 0], [1, 0, 1], [1, 0, 2], [1, 1, 0], [1, 1, 1], [1, 1, 2], [1, 2, 0], [1, 2, 1], [1, 2, 2]].contains [b, c, d]) = true := by decide +kernel
  have m := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 k b (mem_threeL hb)) c (mem_threeL hc)) d (mem_threeL hd)
  rw [h, Bool.not_true, Bool.false_or] at m
  simpa only [List.mem_cons, List.cons.injEq, List.not_mem_nil, and_true, or_false] using List.contains_iff_mem.1 m
theorem z0 {b c d : Nat} (hb : b < 3) (hc : c < 3) (hd : d < 3) (h : nrm [b, c, d] = true) : okP (ent (wa 0)) (ent (wb 0)) (env 0 b c d) (all4 0 (3 * b + 9 * c + 27 * d)) = true := by
  rcases bcd hb hc hd h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact z0_000
  · exact z0_001
  · exact z0_010
  · exact z0_011
  · exact z0_012
  · exact z0_100
  · exact z0_101
  · exact z0_102
  · exact z0_110
  · exact z0_111
  · exact z0_112
  · exact z0_120
  · exact z0_121
  · exact z0_122
theorem z1 {b c d : Nat} (hb : b < 3) (hc : c < 3) (hd : d < 3) (h : nrm [b, c, d] = true) : okP (ent (wa 1)) (ent (wb 1)) (env 0 b c d) (all4 1 (3 * b + 9 * c + 27 * d)) = true := by
  rcases bcd hb hc hd h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact z1_000
  · exact z1_001
  · exact z1_010
  · exact z1_011
  · exact z1_012
  · exact z1_100
  · exact z1_101
  · exact z1_102
  · exact z1_110
  · exact z1_111
  · exact z1_112
  · exact z1_120
  · exact z1_121
  · exact z1_122
theorem z2 {b c d : Nat} (hb : b < 3) (hc : c < 3) (hd : d < 3) (h : nrm [b, c, d] = true) : okP (ent (wa 2)) (ent (wb 2)) (env 0 b c d) (all4 2 (3 * b + 9 * c + 27 * d)) = true := by
  rcases bcd hb hc hd h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact z2_000
  · exact z2_001
  · exact z2_010
  · exact z2_011
  · exact z2_012
  · exact z2_100
  · exact z2_101
  · exact z2_102
  · exact z2_110
  · exact z2_111
  · exact z2_112
  · exact z2_120
  · exact z2_121
  · exact z2_122
theorem z3 {b c d : Nat} (hb : b < 3) (hc : c < 3) (hd : d < 3) (h : nrm [b, c, d] = true) : okP (ent (wa 3)) (ent (wb 3)) (env 0 b c d) (all4 3 (3 * b + 9 * c + 27 * d)) = true := by
  rcases bcd hb hc hd h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact z3_000
  · exact z3_001
  · exact z3_010
  · exact z3_011
  · exact z3_012
  · exact z3_100
  · exact z3_101
  · exact z3_102
  · exact z3_110
  · exact z3_111
  · exact z3_112
  · exact z3_120
  · exact z3_121
  · exact z3_122
theorem z4 {b c d : Nat} (hb : b < 3) (hc : c < 3) (hd : d < 3) (h : nrm [b, c, d] = true) : okP (ent (wa 4)) (ent (wb 4)) (env 0 b c d) (all4 4 (3 * b + 9 * c + 27 * d)) = true := by
  rcases bcd hb hc hd h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact z4_000
  · exact z4_001
  · exact z4_010
  · exact z4_011
  · exact z4_012
  · exact z4_100
  · exact z4_101
  · exact z4_102
  · exact z4_110
  · exact z4_111
  · exact z4_112
  · exact z4_120
  · exact z4_121
  · exact z4_122
theorem zeros {k b c d : Nat} (hk : k < 5) (hb : b < 3) (hc : c < 3) (hd : d < 3) (h : nrm [b, c, d] = true) : okP (ent (wa k)) (ent (wb k)) (env 0 b c d) (all4 k (3 * b + 9 * c + 27 * d)) = true := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl
  · exact z0 hb hc hd h
  · exact z1 hb hc hd h
  · exact z2 hb hc hd h
  · exact z3 hb hc hd h
  · exact z4 hb hc hd h
theorem not_hit {l : List Nat} {r : Nat} (h : (!hit l r) = true) : ∀ z, z ∈ l → z % 6561 ≠ r := by
  intro z hz e
  have : hit l r = true := List.any_eq_true.2 ⟨z, hz, by rw [← e]; exact Nat.beq_refl _⟩
  rw [this] at h; exact Bool.noConfusion h
theorem strict_of_known {k I : Nat} (hk : k < 5) (h : known0 k I = true) : 1 ≤ H (ent (wa k)) (ent (wb k)) (cf (up I)) 0 1 2 0 1 2 3 := by
  unfold known0 known1 known2 nrmI at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2, h3⟩, h4, h5⟩, h6⟩, h7⟩ := h
  have hI : I < 531441 := Nat.le_of_ble_eq_true h1
  have h8 : up I 8 = 0 := Nat.eq_of_beq_eq_true h2
  have l9 := up_lt I 9
  have l10 := up_lt I 10
  have l11 := up_lt I 11
  have e1 : I / 6561 = 3 * up I 9 + 9 * up I 10 + 27 * up I 11 := by
    have g8 : I / 3 ^ 8 % 3 = 0 := h8
    show I / 6561 = 3 * (I / 3 ^ 9 % 3) + 9 * (I / 3 ^ 10 % 3) + 27 * (I / 3 ^ 11 % 3)
    omega
  have hz := zeros hk l9 l10 l11 h3
  rw [← e1] at hz
  have hm : ∀ r, r ∈ all4 k (I / 6561) → r < 6561 := by
    intro r hr
    obtain ⟨z, _, rfl⟩ := List.mem_map.1 hr
    exact Nat.mod_lt _ (by decide)
  have hlen : (all4 k (I / 6561)).length ≤ 100000 :=
    Nat.le_of_ble_eq_true (List.all_eq_true.1 (List.all_eq_true.1 lengths k (mem_five hk)) (I / 6561) (mem_down_of (by omega)))
  have e2 : ix3 8 (up I) = I % 6561 := by
    show 0 + I / 3 ^ 0 % 3 * 3 ^ 0 + I / 3 ^ 1 % 3 * 3 ^ 1 + I / 3 ^ 2 % 3 * 3 ^ 2 + I / 3 ^ 3 % 3 * 3 ^ 3 + I / 3 ^ 4 % 3 * 3 ^ 4 + I / 3 ^ 5 % 3 * 3 ^ 5 + I / 3 ^ 6 % 3 * 3 ^ 6 + I / 3 ^ 7 % 3 * 3 ^ 7 = I % 6561
    omega
  have hn : ix3 8 (up I) ∉ all4 k (I / 6561) := by
    rw [e2]
    intro hr
    obtain ⟨z, hz, e⟩ := List.mem_map.1 hr
    simp only [List.mem_append] at hz
    rcases hz with (hz | hz) | (hz | hz)
    · exact not_hit h7 z hz e
    · exact not_hit h6 z hz e
    · exact not_hit h4 z hz e
    · exact not_hit h5 z hz e
  have hw := word_pos (ent (wa k)) (ent (wb k)) (List.all_eq_true.1 refl_ok k (mem_five hk)) 0 (up I 9) (up I 10) (up I 11) (by decide) l9 l10 l11 (all4 k (I / 6561)) hm hlen hz (up I) (fun i _ => up_lt I i) hn
  have e3 : H (ent (wa k)) (ent (wb k)) (cf (mrg (env 0 (up I 9) (up I 10) (up I 11)) (up I))) 0 1 2 0 1 2 3 = H (ent (wa k)) (ent (wb k)) (cf (up I)) 0 1 2 0 1 2 3 := by
    apply H_pages
    intro i j hi hj
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;> first | rfl | exact h8.symm
  rw [e3] at hw; exact hw
/-- patterns for which the inequality of the certificate is strict -/
theorem rare0 {k I : Nat} (hk : k < 5) (h : known0 k I = true) : Rare (cpat k I) :=
  rare_strict.mono fun C _ hC => ⟨pat_dist hk hC.1, by rw [H_pat hk hC]; exact strict_of_known hk h⟩

theorem wit_spec {known : Nat → Nat → Bool} {D : List (List (List Nat))} {k : Nat} (h : wit known D k = true) {pr z : Nat} (hp : pr < 81) (hz : z ∈ row D k pr) : step known k (z % 6561 + 6561 * pr) (z / 6561) = true :=
  List.all_eq_true.1 (List.all_eq_true.1 h pr (mem_down_of hp)) z hz
theorem hit_spec {l : List Nat} {r : Nat} (h : hit l r = true) : ∃ z, z ∈ l ∧ z % 6561 = r := by
  obtain ⟨z, hz, e⟩ := List.any_eq_true.1 h
  exact ⟨z, hz, Nat.eq_of_beq_eq_true e⟩
theorem nrmI_lt {I : Nat} (h : nrmI I = true) : I / 6561 < 81 := by
  unfold nrmI at h
  rw [Bool.and_eq_true] at h
  have : I < 531441 := Nat.le_of_ble_eq_true h.1
  omega
theorem rare1 {k I : Nat} (hk : k < 5) (h : known1 k I = true) : Rare (cpat k I) := by
  cases e : hit (row D1 k (Nat.div I 6561)) (Nat.mod I 6561)
  · exact rare0 hk (by unfold known0; rw [h, e]; rfl)
  · obtain ⟨z, hz, e1⟩ := hit_spec e
    have hp : I / 6561 < 81 := by
      unfold known1 known2 at h
      simp only [Bool.and_eq_true] at h
      exact nrmI_lt h.1.1
    have hw : wit known0 D1 k = true := by
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl
      · exact wit1_0
      · exact wit1_1
      · exact wit1_2
      · exact wit1_3
      · exact wit1_4
    have hs := wit_spec hw hp hz
    rw [show z % 6561 + 6561 * (I / 6561) = I by rw [show z % 6561 = I % 6561 from e1]; exact Nat.mod_add_div I 6561] at hs
    exact step_rare hk hs fun k' I' hk' h' => rare0 hk' h'
/-- all patterns that are not in `D3` or `D4` -/
theorem rare2 {k I : Nat} (hk : k < 5) (h : known2 k I = true) : Rare (cpat k I) := by
  cases e : hit (row D2 k (Nat.div I 6561)) (Nat.mod I 6561)
  · exact rare1 hk (by unfold known1; rw [h, e]; rfl)
  · obtain ⟨z, hz, e1⟩ := hit_spec e
    have hp : I / 6561 < 81 := by
      unfold known2 at h
      simp only [Bool.and_eq_true] at h
      exact nrmI_lt h.1
    have hw : wit known1 D2 k = true := by
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl
      · exact wit2_0
      · exact wit2_1
      · exact wit2_2
      · exact wit2_3
      · exact wit2_4
    have hs := wit_spec hw hp hz
    rw [show z % 6561 + 6561 * (I / 6561) = I by rw [show z % 6561 = I % 6561 from e1]; exact Nat.mod_add_div I 6561] at hs
    exact step_rare hk hs fun k' I' hk' h' => rare1 hk' h'
end BookCrossing.Stable
