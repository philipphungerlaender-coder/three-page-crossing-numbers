import BookCrossing.Defs
/-!
# The number of crossings saved by two groups of wrong edges

For `m = 3 a + 1` a drawing is given by three numbers `i`, `k` and `l`. One group of the second part has `i` vertices less than `⌊n / 3⌋`. At one corner `k` vertices of a group of the second part get a wrong edge to the same vertex, at the
other corner `l` vertices. `saving m n i k l` is the number of crossings that the best drawing of this kind saves compared with the construction. For `i = 0` this is `w m n k l`.
-/
namespace BookCrossing

/-- `k (k - 1) / 2` for `e = 0`, and `⌊(k - e) ^ 2 / 4⌋` for `e ≥ 1` (this is 0 for `k ≤ e`) -/
def bonus (e k : Nat) : Nat := if e = 0 then k * (k - 1) / 2 else (k - e) * (k - e) / 4

/-- The number of crossings saved by a drawing for `m ≡ 1 (mod 3)`, compared with `⌊(m - 1) (m - 2) / 6⌋ ⌊(n - 1) (n - 2) / 6⌋`. One group of the second part has `n0 = n / 3 - i` vertices, the other two groups
have `n1 = ⌊(n - n0) / 2⌋` and `n2 = ⌈(n - n0) / 2⌉` vertices, and `k` and `l` are the numbers of edges on another page at the two corners. -/
def saving (m n i k l : Nat) : Int :=
  let a : Int := (m / 3 : Nat)
  let n0 := n / 3 - i; let n1 := (n - n0) / 2; let n2 := (n - n0 + 1) / 2
  (k + l) * n0 - a * (k * ((k : Int) - (n2 - n0 : Nat)) + l * ((l : Int) - (n1 - n0 : Nat))) - k * l + (max (bonus (n2 - n0) k) (bonus (n1 - n0) l) : Nat)
    - (a * a + a - 1) * ((n0 * (n0 - 1) / 2 + n1 * (n1 - 1) / 2 + n2 * (n2 - 1) / 2 : Nat) - ((n - 1) * (n - 2) / 6 : Nat))

/-- the maximum of `F 0, F 1, …, F r` -/
def maxUpTo (F : Nat → Int) : Nat → Int
  | 0 => F 0
  | r + 1 => max (maxUpTo F r) (F (r + 1))

/-- How many crossings are saved compared with `⌊(m - 1) (m - 2) / 6⌋ ⌊(n - 1) (n - 2) / 6⌋`; here `m ≤ n`. For `m ≡ 1 (mod 3)` this is the maximum of `saving m n i k l` over `i ≤ 2` and all `k, l`, where `k, l ≤ m / 3` if `i = 0`. -/
def gain (m n : Nat) : Nat :=
  if m % 3 = 1 then (maxUpTo (fun i => maxUpTo (fun k => maxUpTo (fun l => saving m n i k l) (if i = 0 then m / 3 else n)) (if i = 0 then m / 3 else n)) 2).toNat
  else if m % 3 = 2 ∧ n % 3 = 1 then 2 * (m / 3) - 1
  else 0

/-- the formula for `i = 0`, without the sizes of the groups -/
def Ratio.w (m n k l : Nat) : Int :=
  let a : Int := (m / 3 : Nat); let b : Int := (n / 3 : Nat)
  if n % 3 = 0 then b * (k + l) - a * (k * k + l * l) - k * l + (max (bonus 0 k) (bonus 0 l) : Nat)
  else if n % 3 = 1 then b * (k + l) - a * (k * k - k + l * l) - k * l + (max (bonus 1 k) (bonus 0 l) : Nat)
  else b * (k + l) - a * (k * k - k + l * l - l) - k * l + (max (bonus 1 k) (bonus 1 l) : Nat)
end BookCrossing
