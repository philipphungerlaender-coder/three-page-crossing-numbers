import BookCrossing.Every.Circle
/-! The number of crossings as a sum over four positions `x < y < z < w`. -/
namespace BookCrossing.Every
open BookCrossing.Order

/-! ## Sums over four positions -/
def Q (L : Nat) (F : Nat → Nat → Nat → Nat → Nat) : Nat := sumN L fun x => sumN L fun y => sumN L fun z => sumN L fun w => F x y z w
theorem Q_congr {L : Nat} {F G : Nat → Nat → Nat → Nat → Nat} (h : ∀ x y z w, F x y z w = G x y z w) : Q L F = Q L G :=
  sumN_congr fun x _ => sumN_congr fun y _ => sumN_congr fun z _ => sumN_congr fun w _ => h x y z w
theorem Q_add (L : Nat) (F G : Nat → Nat → Nat → Nat → Nat) : Q L (fun x y z w => F x y z w + G x y z w) = Q L F + Q L G := by
  unfold Q; simp only [sumN_add]
theorem Q12 (L : Nat) (F : Nat → Nat → Nat → Nat → Nat) : Q L F = Q L fun x y z w => F y x z w := sumN_comm L L fun x y => sumN L fun z => sumN L fun w => F x y z w
theorem Q23 (L : Nat) (F : Nat → Nat → Nat → Nat → Nat) : Q L F = Q L fun x y z w => F x z y w := sumN_congr fun x _ => sumN_comm L L fun y z => sumN L fun w => F x y z w
theorem Q34 (L : Nat) (F : Nat → Nat → Nat → Nat → Nat) : Q L F = Q L fun x y z w => F x y w z := sumN_congr fun x _ => sumN_congr fun y _ => sumN_comm L L fun z w => F x y z w
theorem perm2 (L : Nat) (F : Nat → Nat → Nat → Nat → Nat) : Q L F = Q L fun x y z w => F w y x z := by rw [Q12, Q23, Q34, Q12]
theorem perm3 (L : Nat) (F : Nat → Nat → Nat → Nat → Nat) : Q L F = Q L fun x y z w => F z x y w := by rw [Q12, Q23]
theorem perm4 (L : Nat) (F : Nat → Nat → Nat → Nat → Nat) : Q L F = Q L fun x y z w => F z x w y := by rw [Q34, Q12, Q23]

section
variable {m n : Nat} (K : Circ m n) (pg : Nat → Nat → Nat) (k : Nat)
/-- the page of the edge between two positions, and `k` if there is no edge -/
def colK (u v : Nat) : Nat := if kind K u = kind K v then k else if kind K u = 1 then pg (K.c u) (K.d v) else pg (K.c v) (K.d u)
theorem colK_symm (u v : Nat) : colK K pg k u v = colK K pg k v u := by
  unfold colK
  rcases bit_cases (kind_le K u) with h1 | h1 <;> rcases bit_cases (kind_le K v) with h2 | h2 <;> rw [h1, h2] <;> rfl
theorem colK_lt (hpg : ∀ a b, pg a b < k) (u v : Nat) : colK K pg k u v < k ↔ kind K u ≠ kind K v := by
  unfold colK
  by_cases h : kind K u = kind K v
  · rw [ite_eq_left h]; exact ⟨fun h1 => absurd h1 (Nat.lt_irrefl _), fun h1 => absurd h h1⟩
  · rw [ite_eq_right h]
    refine ⟨fun _ => h, fun _ => ?_⟩
    split <;> exact hpg _ _
/-- `1` if `u v` and `u' v'` are edges on the same page, where `u` and `u'` belong to the first part -/
def wp (u v u' v' : Nat) : Nat := if kind K u = 1 ∧ kind K v = 0 ∧ kind K u' = 1 ∧ kind K v' = 0 ∧ pg (K.c u) (K.d v) = pg (K.c u') (K.d v') then 1 else 0
theorem wp_symm (u v u' v' : Nat) : wp K pg u v u' v' = wp K pg u' v' u v := by
  unfold wp
  by_cases h : kind K u = 1 ∧ kind K v = 0 ∧ kind K u' = 1 ∧ kind K v' = 0 ∧ pg (K.c u) (K.d v) = pg (K.c u') (K.d v')
  · rw [ite_eq_left h, ite_eq_left ⟨h.2.2.1, h.2.2.2.1, h.1, h.2.1, h.2.2.2.2.symm⟩]
  · rw [ite_eq_right h, ite_eq_right fun h' => h ⟨h'.2.2.1, h'.2.2.2.1, h'.1, h'.2.1, h'.2.2.2.2.symm⟩]
theorem col_wp (hpg : ∀ a b, pg a b < k) (x y z w : Nat) : (if colK K pg k x z < k ∧ colK K pg k x z = colK K pg k y w then 1 else 0) = wp K pg x z y w + wp K pg w y x z + wp K pg z x y w + wp K pg z x w y := by
  rw [wp_symm K pg w y x z]
  have e := colK_lt K pg k hpg x z
  unfold wp
  by_cases h : kind K x = kind K z
  · rw [ite_eq_right fun h1 => e.1 h1.1 h]
    rcases bit_cases (kind_le K x) with h1 | h1 <;> rw [← h, h1] <;> simp
  · by_cases h' : kind K y = kind K w
    · rw [ite_eq_right (c := colK K pg k x z < k ∧ colK K pg k x z = colK K pg k y w) fun h1 => (colK_lt K pg k hpg y w).1 (h1.2 ▸ h1.1) h']
      rcases bit_cases (kind_le K y) with h1 | h1 <;> rw [← h', h1] <;> simp
    · simp only [e.2 h, true_and]
      unfold colK
      rw [ite_eq_right h, ite_eq_right h']
      rcases bit_cases (kind_le K x) with h1 | h1 <;> rcases bit_cases (kind_le K z) with h2 | h2 <;> rw [h1, h2] at h <;> try exact absurd rfl h
      all_goals rcases bit_cases (kind_le K y) with h3 | h3 <;> rcases bit_cases (kind_le K w) with h4 | h4 <;> rw [h3, h4] at h' <;> try exact absurd rfl h'
      all_goals rw [h1, h2, h3, h4]; simp
/-- the four orders in which `u v` and `u' v'` with `v < v'` cross -/
def ord (u v u' v' : Nat) : Nat := (if u < u' ∧ u' < v ∧ v < v' then 1 else 0) + (if u' < v ∧ v < v' ∧ v' < u then 1 else 0) + (if v < u' ∧ u' < u ∧ u < v' then 1 else 0) + if v < v' ∧ v' < u ∧ u < u' then 1 else 0
theorem one_ite_mul (P : Prop) [Decidable P] (x : Nat) : (if P then 1 else 0) * x = if P then x else 0 := by split <;> simp
theorem TG_positions (hpg : ∀ a b, pg a b < k) (L : Nat) : TG (colK K pg k) k L = Q L fun u v u' v' => ord u v u' v' * wp K pg u v u' v' := by
  have h1 : TG (colK K pg k) k L = Q L fun x y z w => if x < y ∧ y < z ∧ z < w then (wp K pg x z y w + wp K pg w y x z + wp K pg z x y w + wp K pg z x w y) else 0 := by
    unfold TG
    rw [← full4]
    exact Q_congr fun x y z w => by rw [col_wp K pg k hpg]
  have h2 : ∀ (P : Prop) [Decidable P] (a b c d : Nat), (if P then a + b + c + d else 0) = (if P then a else 0) + (if P then b else 0) + (if P then c else 0) + if P then d else 0 := fun P _ a b c d => by split <;> omega
  rw [h1, Q_congr fun x y z w => h2 (x < y ∧ y < z ∧ z < w) _ _ _ _, Q_add, Q_add, Q_add,
    ← Q23 L fun u v u' v' => if u < u' ∧ u' < v ∧ v < v' then wp K pg u v u' v' else 0,
    ← perm2 L fun u v u' v' => if u' < v ∧ v < v' ∧ v' < u then wp K pg u v u' v' else 0,
    ← perm3 L fun u v u' v' => if v < u' ∧ u' < u ∧ u < v' then wp K pg u v u' v' else 0,
    ← perm4 L fun u v u' v' => if v < v' ∧ v' < u ∧ u < u' then wp K pg u v u' v' else 0, ← Q_add, ← Q_add, ← Q_add]
  refine Q_congr fun u v u' v' => ?_
  unfold ord
  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, one_ite_mul, one_ite_mul, one_ite_mul, one_ite_mul]

theorem ord_tt {x y x' y' : Nat} (h1 : x ≠ y) (h2 : x ≠ y') (h3 : x' ≠ y) (h4 : x' ≠ y') (h5 : x ≠ x') (h6 : y < y') :
    ord x y x' y' = if tt x x' - tt x y' - tt y x' + tt y y' ≠ 0 then 1 else 0 := by
  have h7 : ¬ y' < y := by omega
  rcases (by omega : (x < y ∧ ¬ y < x) ∨ (y < x ∧ ¬ x < y)) with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases (by omega : (x < y' ∧ ¬ y' < x) ∨ (y' < x ∧ ¬ x < y')) with ⟨a2, b2⟩ | ⟨a2, b2⟩ <;>
    rcases (by omega : (x' < y ∧ ¬ y < x') ∨ (y < x' ∧ ¬ x' < y)) with ⟨a3, b3⟩ | ⟨a3, b3⟩ <;> rcases (by omega : (x' < y' ∧ ¬ y' < x') ∨ (y' < x' ∧ ¬ x' < y')) with ⟨a4, b4⟩ | ⟨a4, b4⟩ <;>
    rcases (by omega : (x < x' ∧ ¬ x' < x) ∨ (x' < x ∧ ¬ x < x')) with ⟨a5, b5⟩ | ⟨a5, b5⟩ <;> first
    | (exfalso; omega)
    | simp [ord, tt, *]
/-- one pair of edges -/
theorem cross_one {a b a' b' : Nat} : (if b < b' ∧ pg a b = pg a' b' ∧ a ≠ a' ∧ K.J a b a' b' ≠ 0 then 1 else 0) =
    ord (K.pa a) (K.pb b) (K.pa a') (K.pb b') * if pg a b = pg a' b' then 1 else 0 := by
  have k1 := K.pa_ne_pb a b
  have k2 := K.pa_ne_pb a b'
  have k3 := K.pa_ne_pb a' b
  have k4 := K.pa_ne_pb a' b'
  have k5 := K.pb_mono (b := b) (b' := b')
  have k6 := K.pa_mono (a := a) (a' := a')
  have k7 := K.pa_mono (a := a') (a' := a)
  by_cases h : pg a b = pg a' b'
  · rw [ite_eq_left h, Nat.mul_one]
    by_cases h1 : b < b'
    · have h2 := k5.2 h1
      by_cases h3 : a = a'
      · subst h3
        rw [ite_eq_right fun h' => h'.2.2.1 rfl]
        unfold ord
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      · rw [ord_tt k1 k2 k3 k4 (by omega) h2]
        by_cases h4 : K.J a b a' b' = 0
        · rw [ite_eq_right fun h' => h'.2.2.2 h4]; exact (ite_eq_right fun h' => h' h4).symm
        · rw [ite_eq_left ⟨h1, h, h3, h4⟩]; exact (ite_eq_left h4).symm
    · rw [ite_eq_right fun h' => h1 h'.1]
      unfold ord
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [ite_eq_right fun h' => h h'.2.1, ite_eq_right h, Nat.mul_zero]
/-- a sum over two b-vertices and two a-vertices -/
theorem sum4 (F : Nat → Nat → Nat → Nat → Nat) : (sumN n fun b => sumN n fun b' => sumN m fun a => sumN m fun a' => F (K.pb b) (K.pb b') (K.pa a) (K.pa a')) =
    Q (m + n) fun v v' u u' => (1 - kind K v) * ((1 - kind K v') * (kind K u * (kind K u' * F v v' u u'))) := by
  have s2 : ∀ x y, (sumN m fun a => sumN m fun a' => F x y (K.pa a) (K.pa a')) = sumN (m + n) fun u => sumN (m + n) fun u' => kind K u * (kind K u' * F x y u u') := fun x y => by
    rw [sumN_congr fun a _ => sum_a K (F x y (K.pa a)), sum_a K fun u => sumN (m + n) fun u' => kind K u' * F x y u u']
    exact sumN_congr fun u _ => (sumN_mul _ _ _).symm
  have s3 : ∀ x, (sumN n fun b' => sumN m fun a => sumN m fun a' => F x (K.pb b') (K.pa a) (K.pa a')) =
      sumN (m + n) fun v' => sumN (m + n) fun u => sumN (m + n) fun u' => (1 - kind K v') * (kind K u * (kind K u' * F x v' u u')) := fun x => by
    rw [sumN_congr fun b' _ => s2 x (K.pb b'), sum_b K fun v' => sumN (m + n) fun u => sumN (m + n) fun u' => kind K u * (kind K u' * F x v' u u')]
    exact sumN_congr fun v' _ => by rw [← sumN_mul]; exact sumN_congr fun u _ => (sumN_mul _ _ _).symm
  rw [sumN_congr fun b _ => s3 (K.pb b), sum_b K fun v => sumN (m + n) fun v' => sumN (m + n) fun u => sumN (m + n) fun u' => (1 - kind K v') * (kind K u * (kind K u' * F v v' u u'))]
  refine sumN_congr fun v _ => ?_
  rw [← sumN_mul]; refine sumN_congr fun v' _ => ?_
  rw [← sumN_mul]; exact sumN_congr fun u _ => (sumN_mul _ _ _).symm
/-- the crossings of a drawing with a given order of the vertices -/
theorem crk_eq (hpg : ∀ a b, pg a b < k) : crk K pg = ((TG (colK K pg k) k (m + n) : Nat) : Int) := by
  have h1 : crk K pg = ((sumN n fun b => sumN n fun b' => sumN m fun a => sumN m fun a' => ord (K.pa a) (K.pb b) (K.pa a') (K.pb b') * if pg a b = pg a' b' then 1 else 0 : Nat) : Int) := by
    unfold crk
    rw [← S_cast]; apply S_congr; intro b _
    rw [← S_cast]; apply S_congr; intro b' _
    rw [← S_cast]; apply S_congr; intro a _
    rw [← S_cast]; apply S_congr; intro a' _
    rw [← cross_one K pg]
    split <;> rfl
  -- the pages as functions of the positions
  have h2 := sum4 K fun v v' u u' => ord u v u' v' * if pg (K.c u) (K.d v) = pg (K.c u') (K.d v') then 1 else 0
  simp only [(K.c_pa _).1, (K.d_pb _).1] at h2
  rw [h1, TG_positions K pg k hpg, perm4, h2]
  congr 1
  refine Q_congr fun v v' u u' => ?_
  unfold wp
  generalize ord u v u' v' = o
  rcases bit_cases (kind_le K u) with h1 | h1 <;> rcases bit_cases (kind_le K v) with h2 | h2 <;> rcases bit_cases (kind_le K u') with h3 | h3 <;> rcases bit_cases (kind_le K v') with h4 | h4 <;> rw [h1, h2, h3, h4] <;> simp
end
end BookCrossing.Every
