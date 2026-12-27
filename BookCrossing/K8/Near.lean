import BookCrossing.K8.Vectors
import BookCrossing.K8.Opt
import BookCrossing.Cyclic.Near
/-! Checks for the vectors: their entries, the pairs of types of the short list, and the pairs of a type of the short list and another type. -/
namespace BookCrossing.K8
open BookCrossing.Cyclic
set_option Elab.async false

theorem flip8 : Flip 8 := by decide +kernel
theorem okA : ∀ p, p < 3 → okList NK (Nat.mul 29 NK.E) (VA p) = true := by decide +kernel
theorem okU : ∀ p, p < 3 → okList NK NK.K1 (XA p) = true := by decide +kernel
theorem a_0_0 : checkL 8 5 (testA NK) (VA 0) (VA 0) 0 = true := by decide +kernel
theorem a_0_1 : checkL 8 5 (testA NK) (VA 0) (VA 0) 1 = true := by decide +kernel
theorem a_0_2 : checkL 8 5 (testA NK) (VA 0) (VA 0) 2 = true := by decide +kernel
theorem a_0_3 : checkL 8 5 (testA NK) (VA 0) (VA 0) 3 = true := by decide +kernel
theorem a_0_4 : checkL 8 5 (testA NK) (VA 0) (VA 0) 4 = true := by decide +kernel
theorem a_0_5 : checkL 8 5 (testA NK) (VA 0) (VA 0) 5 = true := by decide +kernel
theorem a_0_6 : checkL 8 5 (testA NK) (VA 0) (VA 0) 6 = true := by decide +kernel
theorem a_0_7 : checkL 8 5 (testA NK) (VA 0) (VA 0) 7 = true := by decide +kernel
theorem u_0_0 : checkL 8 9 (testU NK) (VA 0) (XA 0) 0 = true := by decide +kernel
theorem u_0_1 : checkL 8 9 (testU NK) (VA 0) (XA 0) 1 = true := by decide +kernel
theorem u_0_2 : checkL 8 9 (testU NK) (VA 0) (XA 0) 2 = true := by decide +kernel
theorem u_0_3 : checkL 8 9 (testU NK) (VA 0) (XA 0) 3 = true := by decide +kernel
theorem u_0_4 : checkL 8 9 (testU NK) (VA 0) (XA 0) 4 = true := by decide +kernel
theorem u_0_5 : checkL 8 9 (testU NK) (VA 0) (XA 0) 5 = true := by decide +kernel
theorem u_0_6 : checkL 8 9 (testU NK) (VA 0) (XA 0) 6 = true := by decide +kernel
theorem u_0_7 : checkL 8 9 (testU NK) (VA 0) (XA 0) 7 = true := by decide +kernel
theorem a_1_0 : checkL 8 5 (testA NK) (VA 1) (VA 1) 0 = true := by decide +kernel
theorem a_1_1 : checkL 8 5 (testA NK) (VA 1) (VA 1) 1 = true := by decide +kernel
theorem a_1_2 : checkL 8 5 (testA NK) (VA 1) (VA 1) 2 = true := by decide +kernel
theorem a_1_3 : checkL 8 5 (testA NK) (VA 1) (VA 1) 3 = true := by decide +kernel
theorem a_1_4 : checkL 8 5 (testA NK) (VA 1) (VA 1) 4 = true := by decide +kernel
theorem a_1_5 : checkL 8 5 (testA NK) (VA 1) (VA 1) 5 = true := by decide +kernel
theorem a_1_6 : checkL 8 5 (testA NK) (VA 1) (VA 1) 6 = true := by decide +kernel
theorem a_1_7 : checkL 8 5 (testA NK) (VA 1) (VA 1) 7 = true := by decide +kernel
theorem u_1_0 : checkL 8 9 (testU NK) (VA 1) (XA 1) 0 = true := by decide +kernel
theorem u_1_1 : checkL 8 9 (testU NK) (VA 1) (XA 1) 1 = true := by decide +kernel
theorem u_1_2 : checkL 8 9 (testU NK) (VA 1) (XA 1) 2 = true := by decide +kernel
theorem u_1_3 : checkL 8 9 (testU NK) (VA 1) (XA 1) 3 = true := by decide +kernel
theorem u_1_4 : checkL 8 9 (testU NK) (VA 1) (XA 1) 4 = true := by decide +kernel
theorem u_1_5 : checkL 8 9 (testU NK) (VA 1) (XA 1) 5 = true := by decide +kernel
theorem u_1_6 : checkL 8 9 (testU NK) (VA 1) (XA 1) 6 = true := by decide +kernel
theorem u_1_7 : checkL 8 9 (testU NK) (VA 1) (XA 1) 7 = true := by decide +kernel
theorem a_2_0 : checkL 8 5 (testA NK) (VA 2) (VA 2) 0 = true := by decide +kernel
theorem a_2_1 : checkL 8 5 (testA NK) (VA 2) (VA 2) 1 = true := by decide +kernel
theorem a_2_2 : checkL 8 5 (testA NK) (VA 2) (VA 2) 2 = true := by decide +kernel
theorem a_2_3 : checkL 8 5 (testA NK) (VA 2) (VA 2) 3 = true := by decide +kernel
theorem a_2_4 : checkL 8 5 (testA NK) (VA 2) (VA 2) 4 = true := by decide +kernel
theorem a_2_5 : checkL 8 5 (testA NK) (VA 2) (VA 2) 5 = true := by decide +kernel
theorem a_2_6 : checkL 8 5 (testA NK) (VA 2) (VA 2) 6 = true := by decide +kernel
theorem a_2_7 : checkL 8 5 (testA NK) (VA 2) (VA 2) 7 = true := by decide +kernel
theorem u_2_0 : checkL 8 9 (testU NK) (VA 2) (XA 2) 0 = true := by decide +kernel
theorem u_2_1 : checkL 8 9 (testU NK) (VA 2) (XA 2) 1 = true := by decide +kernel
theorem u_2_2 : checkL 8 9 (testU NK) (VA 2) (XA 2) 2 = true := by decide +kernel
theorem u_2_3 : checkL 8 9 (testU NK) (VA 2) (XA 2) 3 = true := by decide +kernel
theorem u_2_4 : checkL 8 9 (testU NK) (VA 2) (XA 2) 4 = true := by decide +kernel
theorem u_2_5 : checkL 8 9 (testU NK) (VA 2) (XA 2) 5 = true := by decide +kernel
theorem u_2_6 : checkL 8 9 (testU NK) (VA 2) (XA 2) 6 = true := by decide +kernel
theorem u_2_7 : checkL 8 9 (testU NK) (VA 2) (XA 2) 7 = true := by decide +kernel
theorem check_a (p : Nat) (hp : p < 3) (d : Nat) (hd : d < 8) : checkL 8 5 (testA NK) (VA p) (VA p) d = true := by
  match p, hp, d, hd with
  | 0, _, 0, _ => exact a_0_0
  | 0, _, 1, _ => exact a_0_1
  | 0, _, 2, _ => exact a_0_2
  | 0, _, 3, _ => exact a_0_3
  | 0, _, 4, _ => exact a_0_4
  | 0, _, 5, _ => exact a_0_5
  | 0, _, 6, _ => exact a_0_6
  | 0, _, 7, _ => exact a_0_7
  | 1, _, 0, _ => exact a_1_0
  | 1, _, 1, _ => exact a_1_1
  | 1, _, 2, _ => exact a_1_2
  | 1, _, 3, _ => exact a_1_3
  | 1, _, 4, _ => exact a_1_4
  | 1, _, 5, _ => exact a_1_5
  | 1, _, 6, _ => exact a_1_6
  | 1, _, 7, _ => exact a_1_7
  | 2, _, 0, _ => exact a_2_0
  | 2, _, 1, _ => exact a_2_1
  | 2, _, 2, _ => exact a_2_2
  | 2, _, 3, _ => exact a_2_3
  | 2, _, 4, _ => exact a_2_4
  | 2, _, 5, _ => exact a_2_5
  | 2, _, 6, _ => exact a_2_6
  | 2, _, 7, _ => exact a_2_7
theorem check_u (p : Nat) (hp : p < 3) (d : Nat) (hd : d < 8) : checkL 8 9 (testU NK) (VA p) (XA p) d = true := by
  match p, hp, d, hd with
  | 0, _, 0, _ => exact u_0_0
  | 0, _, 1, _ => exact u_0_1
  | 0, _, 2, _ => exact u_0_2
  | 0, _, 3, _ => exact u_0_3
  | 0, _, 4, _ => exact u_0_4
  | 0, _, 5, _ => exact u_0_5
  | 0, _, 6, _ => exact u_0_6
  | 0, _, 7, _ => exact u_0_7
  | 1, _, 0, _ => exact u_1_0
  | 1, _, 1, _ => exact u_1_1
  | 1, _, 2, _ => exact u_1_2
  | 1, _, 3, _ => exact u_1_3
  | 1, _, 4, _ => exact u_1_4
  | 1, _, 5, _ => exact u_1_5
  | 1, _, 6, _ => exact u_1_6
  | 1, _, 7, _ => exact u_1_7
  | 2, _, 0, _ => exact u_2_0
  | 2, _, 1, _ => exact u_2_1
  | 2, _, 2, _ => exact u_2_2
  | 2, _, 3, _ => exact u_2_3
  | 2, _, 4, _ => exact u_2_4
  | 2, _, 5, _ => exact u_2_5
  | 2, _, 6, _ => exact u_2_6
  | 2, _, 7, _ => exact u_2_7

/-- one word for every permutation of the pages -/
def words : List (List Bool) := [[], [true], [false], [true, false], [false, true], [true, false, true]]
/-- the types of the list `near` belong to the short list, and they have vectors for all parts except for their own part, or they are types with 8 crossings and have vectors -/
def inLists (d : Nat) (e : Nat × Nat) : Bool := match e.2 with
  | 2 => and (F.any fun f => and (Nat.beq f.d d) (Nat.beq f.c e.1)) ((List.range 3).all fun p => or (and (Nat.beq d (3 * p)) ((base.getD p []).any fun b => Nat.beq b e.1)) (((VA p).getD d []).any fun x => Nat.beq x.c e.1))
  | 1 => (List.range 3).all fun p => ((XA p).getD d []).any fun x => Nat.beq x.c e.1
  | _ => false
theorem near_lists : ∀ d, d < 8 → (near.getD d []).all (inLists d) = true := by decide +kernel
/-- types in different parts of the base cluster have no crossings -/
theorem base_zero : ∀ p, p < 3 → ∀ p', p' < p → (base.getD p' []).all (fun a => (base.getD p []).all fun b => Nat.beq (crD 8 (Nat.sub (3 * p) (3 * p')) (uncode a) (uncode b)) 0) = true := by decide +kernel
/-- the inverse permutation of the pages maps the part `p` of the base cluster to the part `p` of the cluster `k` -/
def isPart (o : Option Opt) (k p : Nat) : Bool := match o with
  | some e => and (Nat.beq e.g (3 * p)) (and (Nat.beq e.k k) (Nat.beq e.p p))
  | none => false
theorem base_part : ∀ k, k < 6 → ∀ p, p < 3 → ∀ b, b ∈ base.getD p [] → isPart (get opt (code 8 fun i => act (words.getD k []).reverse (uncode b i))) k p = true := by decide +kernel
theorem word_rev : ∀ k, k < 6 → ∀ x, x < 3 → act (words.getD k []).reverse (act (words.getD k []) x) = x := by decide +kernel
end BookCrossing.K8
