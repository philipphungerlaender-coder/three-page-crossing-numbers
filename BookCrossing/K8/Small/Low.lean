import BookCrossing.K8.Low
import BookCrossing.K8.Small.Sep.All
import BookCrossing.K8.Small.E38.All
import BookCrossing.K8.Small.E35.All
import BookCrossing.K8.Small.E32.All
import BookCrossing.K8.Small.E31.All
import BookCrossing.K8.Small.E29.All
import BookCrossing.K8.Small.E28.All
import BookCrossing.K8.Small.E26.All
import BookCrossing.K8.Small.E25.All
import BookCrossing.K8.Small.E24.All
import BookCrossing.K8.Small.E23.All
import BookCrossing.K8.Small.E22.All
import BookCrossing.K8.Small.E21.All
/-!
Better lower bounds for lists of 8 to 38 types that miss a part of every cluster.
The certificate `Small.Sep` excludes all lists with few crossings that contain a type outside of the set of `Small/Base.lean`. The other lists are treated in `Small/E*`.
-/
namespace BookCrossing.K8
open BookCrossing BookCrossing.Check BookCrossing.Cyclic

/-- a page function without a mark belongs to the set -/
theorem in_set (y : Ty 8) (h : ¬Small.Sep.E.mark Small.Sep.dm (code 8 (rel y)) = true) : dgt 11 Small.inv (code 8 (rel y)) < 1302 ∧ dgt 13 Small.cds (dgt 11 Small.inv (code 8 (rel y))) = code 8 (rel y) := by
  have h1 := allI_sound _ 8 0 Small.Sep.ins (rel y) (rel_lt y)
  rw [Nat.zero_add, Bool.or_eq_true, Bool.and_eq_true] at h1
  obtain ⟨h2, h3⟩ := h1.resolve_left h
  exact ⟨Nat.le_of_ble_eq_true h2, Nat.eq_of_beq_eq_true h3⟩
theorem in_of {C : DC} (hi : C.inv = Small.inv) (hc : C.cds = Small.cds) (hN : C.N = 1302) {e : Nat} (h : dgt 11 Small.inv e < 1302 ∧ dgt 13 Small.cds (dgt 11 Small.inv e) = e) : C.In e := by
  unfold DC.In DC.ix DC.cdA; rw [hi, hc, hN]; exact h
/-- either there is a type outside of the set, or all types belong to it -/
theorem split {T : List (Ty 8)} {B : Int} (h1 : (∃ z, z ∈ T ∧ Small.Sep.E.mark Small.Sep.dm (code 8 (rel z)) = true) → B < co T)
    (h2 : (∀ y, y ∈ T → dgt 11 Small.inv (code 8 (rel y)) < 1302 ∧ dgt 13 Small.cds (dgt 11 Small.inv (code 8 (rel y))) = code 8 (rel y)) → B < co T) : B < co T := by
  by_cases hz : ∃ z, z ∈ T ∧ Small.Sep.E.mark Small.Sep.dm (code 8 (rel z)) = true
  · exact h1 hz
  · exact h2 fun y hy => in_set y fun e => hz ⟨y, hy, e⟩
theorem fin {T : List (Ty 8)} {B : Int} {n : Nat} (h : B < co T) (hl : T.length = n) (ht : LB n ≤ 6 * (B + 1) - 7 * ((n : Int) * n) + 21 * n) : LB n ≤ 6 * co T - 7 * ((T.length : Int) * T.length) + 21 * T.length := by
  rw [hl]; omega
theorem low_set (T : List (Ty 8)) (h : Miss T) : ∀ i : Nat, i < 31 → T.length = 8 + i → LB (8 + i) ≤ 6 * co T - 7 * ((T.length : Int) * T.length) + 21 * T.length
  | 0, _, hl => fin (B := 34) (Small.Sep.all8 T h hl) hl (by decide)
  | 1, _, hl => fin (B := 51) (Small.Sep.all9 T h hl) hl (by decide)
  | 2, _, hl => fin (B := 70) (Small.Sep.all10 T h hl) hl (by decide)
  | 3, _, hl => fin (B := 92) (Small.Sep.all11 T h hl) hl (by decide)
  | 4, _, hl => fin (B := 116) (Small.Sep.all12 T h hl) hl (by decide)
  | 5, _, hl => fin (B := 142) (Small.Sep.all13 T h hl) hl (by decide)
  | 6, _, hl => fin (B := 171) (Small.Sep.all14 T h hl) hl (by decide)
  | 7, _, hl => fin (B := 202) (split (Small.Sep.out15 T h hl) fun hD => Small.E21.low15 T h (fun y hy => in_of Small.E21.vE Small.E21.cE Small.E21.nE (hD y hy)) hl) hl (by decide)
  | 8, _, hl => fin (B := 235) (split (Small.Sep.out16 T h hl) fun hD => Small.E21.low16 T h (fun y hy => in_of Small.E21.vE Small.E21.cE Small.E21.nE (hD y hy)) hl) hl (by decide)
  | 9, _, hl => fin (B := 271) (split (Small.Sep.out17 T h hl) fun hD => Small.E21.low17 T h (fun y hy => in_of Small.E21.vE Small.E21.cE Small.E21.nE (hD y hy)) hl) hl (by decide)
  | 10, _, hl => fin (B := 309) (split (Small.Sep.out18 T h hl) fun hD => Small.E21.low18 T h (fun y hy => in_of Small.E21.vE Small.E21.cE Small.E21.nE (hD y hy)) hl) hl (by decide)
  | 11, _, hl => fin (B := 349) (split (Small.Sep.out19 T h hl) fun hD => Small.E21.low19 T h (fun y hy => in_of Small.E21.vE Small.E21.cE Small.E21.nE (hD y hy)) hl) hl (by decide)
  | 12, _, hl => fin (B := 392) (split (Small.Sep.out20 T h hl) fun hD => Small.E21.low20 T h (fun y hy => in_of Small.E21.vE Small.E21.cE Small.E21.nE (hD y hy)) hl) hl (by decide)
  | 13, _, hl => fin (B := 437) (split (Small.Sep.out21 T h hl) fun hD => Small.E21.low21 T h (fun y hy => in_of Small.E21.vE Small.E21.cE Small.E21.nE (hD y hy)) hl) hl (by decide)
  | 14, _, hl => fin (B := 484) (split (Small.Sep.out22 T h hl) fun hD => Small.E22.low22 T h (fun y hy => in_of Small.E22.vE Small.E22.cE Small.E22.nE (hD y hy)) hl) hl (by decide)
  | 15, _, hl => fin (B := 534) (split (Small.Sep.out23 T h hl) fun hD => Small.E23.low23 T h (fun y hy => in_of Small.E23.vE Small.E23.cE Small.E23.nE (hD y hy)) hl) hl (by decide)
  | 16, _, hl => fin (B := 586) (split (Small.Sep.out24 T h hl) fun hD => Small.E24.low24 T h (fun y hy => in_of Small.E24.vE Small.E24.cE Small.E24.nE (hD y hy)) hl) hl (by decide)
  | 17, _, hl => fin (B := 640) (split (Small.Sep.out25 T h hl) fun hD => Small.E25.low25 T h (fun y hy => in_of Small.E25.vE Small.E25.cE Small.E25.nE (hD y hy)) hl) hl (by decide)
  | 18, _, hl => fin (B := 697) (split (Small.Sep.out26 T h hl) fun hD => Small.E26.low26 T h (fun y hy => in_of Small.E26.vE Small.E26.cE Small.E26.nE (hD y hy)) hl) hl (by decide)
  | 19, _, hl => fin (B := 754) (split (Small.Sep.out27 T h hl) fun hD => Small.E28.low27 T h (fun y hy => in_of Small.E28.vE Small.E28.cE Small.E28.nE (hD y hy)) hl) hl (by decide)
  | 20, _, hl => fin (B := 815) (split (Small.Sep.out28 T h hl) fun hD => Small.E28.low28 T h (fun y hy => in_of Small.E28.vE Small.E28.cE Small.E28.nE (hD y hy)) hl) hl (by decide)
  | 21, _, hl => fin (B := 879) (split (Small.Sep.out29 T h hl) fun hD => Small.E29.low29 T h (fun y hy => in_of Small.E29.vE Small.E29.cE Small.E29.nE (hD y hy)) hl) hl (by decide)
  | 22, _, hl => fin (B := 943) (split (Small.Sep.out30 T h hl) fun hD => Small.E31.low30 T h (fun y hy => in_of Small.E31.vE Small.E31.cE Small.E31.nE (hD y hy)) hl) hl (by decide)
  | 23, _, hl => fin (B := 1011) (split (Small.Sep.out31 T h hl) fun hD => Small.E31.low31 T h (fun y hy => in_of Small.E31.vE Small.E31.cE Small.E31.nE (hD y hy)) hl) hl (by decide)
  | 24, _, hl => fin (B := 1082) (split (Small.Sep.out32 T h hl) fun hD => Small.E32.low32 T h (fun y hy => in_of Small.E32.vE Small.E32.cE Small.E32.nE (hD y hy)) hl) hl (by decide)
  | 25, _, hl => fin (B := 1153) (split (Small.Sep.out33 T h hl) fun hD => Small.E35.low33 T h (fun y hy => in_of Small.E35.vE Small.E35.cE Small.E35.nE (hD y hy)) hl) hl (by decide)
  | 26, _, hl => fin (B := 1228) (split (Small.Sep.out34 T h hl) fun hD => Small.E35.low34 T h (fun y hy => in_of Small.E35.vE Small.E35.cE Small.E35.nE (hD y hy)) hl) hl (by decide)
  | 27, _, hl => fin (B := 1306) (split (Small.Sep.out35 T h hl) fun hD => Small.E35.low35 T h (fun y hy => in_of Small.E35.vE Small.E35.cE Small.E35.nE (hD y hy)) hl) hl (by decide)
  | 28, _, hl => fin (B := 1384) (split (Small.Sep.out36 T h hl) fun hD => Small.E38.low36 T h (fun y hy => in_of Small.E38.vE Small.E38.cE Small.E38.nE (hD y hy)) hl) hl (by decide)
  | 29, _, hl => fin (B := 1466) (split (Small.Sep.out37 T h hl) fun hD => Small.E38.low37 T h (fun y hy => in_of Small.E38.vE Small.E38.cE Small.E38.nE (hD y hy)) hl) hl (by decide)
  | 30, _, hl => fin (B := 1551) (split (Small.Sep.out38 T h hl) fun hD => Small.E38.low38 T h (fun y hy => in_of Small.E38.vE Small.E38.cE Small.E38.nE (hD y hy)) hl) hl (by decide)
  | _ + 31, h, _ => absurd h (by omega)
/-- the lower bound for all lists that miss a part of every cluster -/
theorem low (T : List (Ty 8)) (h : Miss T) : LB T.length ≤ 6 * co T - 7 * ((T.length : Int) * T.length) + 21 * T.length := by
  by_cases h1 : 8 ≤ T.length ∧ T.length < 39
  · have := low_set T h (T.length - 8) (by omega) (by omega)
    rwa [show 8 + (T.length - 8) = T.length by omega] at this
  · exact low_far T h (by omega)
end BookCrossing.K8
