import BookCrossing.Order.Sum
/-! # Homogeneous linear systems with more unknowns than equations -/
namespace BookCrossing.Order

/-- A homogeneous system with fewer equations than unknowns has a nonzero integer solution. -/
theorem kernel_coef : ∀ (N : Nat) (E : List (Nat → Int)), E.length < N → ∃ z : Nat → Int, (∃ u, u < N ∧ z u ≠ 0) ∧ ∀ f, f ∈ E → S N (fun u => f u * z u) = 0
  | 0, _, h => absurd h (by omega)
  | N + 1, E, h => by
    by_cases h0 : ∃ f, f ∈ E ∧ f N ≠ 0
    · obtain ⟨f, hf, hN⟩ := h0
      obtain ⟨E1, E2, rfl⟩ := List.append_of_mem hf
      have hl : ((E1 ++ E2).map fun g u => f N * g u - g N * f u).length < N := by
        rw [List.length_map]
        simp only [List.length_append, List.length_cons] at h ⊢
        omega
      obtain ⟨z, ⟨u, hu, hz⟩, h1⟩ := kernel_coef N _ hl
      refine ⟨fun u => if u = N then - S N (fun u => f u * z u) else f N * z u, ⟨u, by omega, ?_⟩, ?_⟩
      · dsimp only
        rw [ite_eq_right (by omega)]
        exact fun h2 => (Int.mul_eq_zero.1 h2).elim hN hz
      · intro g hg
        have key : ∀ g : Nat → Int, S (N + 1) (fun u => g u * (if u = N then - S N (fun u => f u * z u) else f N * z u)) = S N fun u => (f N * g u - g N * f u) * z u := by
          intro g
          rw [S_succ, ite_eq_left rfl, S_congr (G := fun u => f N * (g u * z u)) fun u hu => by rw [ite_eq_right (by omega)]; exact Int.mul_left_comm .., S_mul]
          have h2 : S N (fun u => (f N * g u - g N * f u) * z u) = S N fun u => f N * (g u * z u) - g N * (f u * z u) := S_ext (fun u => by grind) N
          rw [h2, S_sub, S_mul, S_mul]
          grind
        rw [key]
        have hg' : g = f ∨ g ∈ E1 ++ E2 := by
          simp only [List.mem_append, List.mem_cons] at hg ⊢
          rcases hg with h | h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        rcases hg' with rfl | hg'
        · exact S_eq_zero fun u _ => by grind
        · exact h1 _ (List.mem_map.2 ⟨g, hg', rfl⟩)
    · refine ⟨fun u => if u = N then 1 else 0, ⟨N, by omega, by dsimp only; rw [ite_eq_left rfl]; decide⟩, fun f hf => ?_⟩
      rw [S_succ]; dsimp only
      rw [ite_eq_left rfl, S_eq_zero fun u hu => by rw [ite_eq_right (by omega)]; simp]
      have : f N = 0 := Classical.byContradiction fun h2 => h0 ⟨f, hf, h2⟩
      rw [this]; rfl

/-- linear functions of an integer vector -/
def Lin (φ : (Nat → Int) → Int) : Prop := (∀ z w, φ (fun u => z u + w u) = φ z + φ w) ∧ ∀ c z, φ (fun u => c * z u) = c * φ z
namespace Lin
theorem coord (u : Nat) : Lin fun z => z u := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
theorem zero : Lin fun _ => 0 := ⟨fun _ _ => rfl, fun _ _ => by simp⟩
theorem add {φ ψ : (Nat → Int) → Int} (h : Lin φ) (k : Lin ψ) : Lin fun z => φ z + ψ z :=
  ⟨fun z w => by dsimp only; rw [h.1, k.1]; omega, fun c z => by dsimp only; rw [h.2, k.2]; grind⟩
theorem smul {φ : (Nat → Int) → Int} (c : Int) (h : Lin φ) : Lin fun z => c * φ z :=
  ⟨fun z w => by dsimp only; rw [h.1]; grind, fun c z => by dsimp only; rw [h.2]; grind⟩
theorem mul_right {φ : (Nat → Int) → Int} (h : Lin φ) (c : Int) : Lin fun z => φ z * c :=
  ⟨fun z w => by dsimp only; rw [h.1]; grind, fun c z => by dsimp only; rw [h.2]; grind⟩
theorem sum {φ : Nat → (Nat → Int) → Int} : ∀ {n : Nat}, (∀ i, i < n → Lin (φ i)) → Lin fun z => S n fun i => φ i z
  | 0, _ => zero
  | n + 1, h => (sum fun i hi => h i (by omega)).add (h n (by omega))
theorem map_zero {φ : (Nat → Int) → Int} (h : Lin φ) : φ (fun _ => 0) = 0 := by
  have := h.2 0 fun _ => 0
  simpa using this
theorem eq_sum {φ : (Nat → Int) → Int} (h : Lin φ) : ∀ (N : Nat) (z : Nat → Int), (∀ u, N ≤ u → z u = 0) → φ z = S N fun u => φ (fun v => if v = u then 1 else 0) * z u
  | 0, z, hz => by rw [show z = fun _ => 0 from funext fun u => hz u (by omega), h.map_zero]; rfl
  | N + 1, z, hz => by
    have h1 := eq_sum h N (fun u => if u = N then 0 else z u) fun u hu => by
      by_cases e : u = N
      · exact ite_eq_left e
      · rw [ite_eq_right e]; exact hz u (by omega)
    have h2 : z = fun u => (fun u => if u = N then 0 else z u) u + (fun u => z N * (fun v => if v = N then 1 else 0) u) u := funext fun u => by
      by_cases e : u = N
      · simp [e]
      · simp [e]
    rw [S_succ]
    have h3 := h.1 (fun u => if u = N then 0 else z u) (fun u => z N * (fun v => if v = N then 1 else 0) u)
    rw [← h2, h.2, h1] at h3
    rw [h3, S_congr (F := fun u => φ (fun v => if v = u then 1 else 0) * if u = N then 0 else z u) fun u hu => by rw [ite_eq_right (by omega)], Int.mul_comm (z N)]
end Lin

/-- the same for a list of linear functions -/
theorem kernel (N : Nat) (E : List ((Nat → Int) → Int)) (hE : ∀ φ, φ ∈ E → Lin φ) (h : E.length < N) :
    ∃ z : Nat → Int, (∃ u, u < N ∧ z u ≠ 0) ∧ ∀ φ, φ ∈ E → φ z = 0 := by
  obtain ⟨z, ⟨u, hu, hz⟩, h1⟩ := kernel_coef N (E.map fun φ u => φ fun v => if v = u then 1 else 0) (by rw [List.length_map]; exact h)
  refine ⟨fun u => if u < N then z u else 0, ⟨u, hu, by dsimp only; rw [ite_eq_left hu]; exact hz⟩, fun φ hφ => ?_⟩
  rw [(hE φ hφ).eq_sum N _ fun u hu => ite_eq_right (by omega)]
  refine Eq.trans (S_congr fun u hu => ?_) (h1 _ (List.mem_map.2 ⟨φ, hφ, rfl⟩))
  rw [ite_eq_left hu]
end BookCrossing.Order
