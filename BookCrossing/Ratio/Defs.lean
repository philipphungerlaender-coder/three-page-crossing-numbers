import BookCrossing.Defs
/-!
# The number of crossings saved by two groups of wrong edges

For `m = 3 a + 1` and `n = 3 b + r` a drawing is given by two numbers `k` and `l`: at one corner `k` vertices of a group of the second part get a wrong edge to the same vertex, at the
other corner `l` vertices. `w m n k l` is the number of crossings that the best drawing of this kind saves compared with the construction.
-/
namespace BookCrossing.Ratio

/-- what further wrong edges save at a corner with `k` wrong edges: `k (k - 1) / 2` if the two groups at this corner have equal sizes, and otherwise `⌊(k - 1) ^ 2 / 4⌋` -/
def bonus (e k : Nat) : Nat := if e = 0 then k * (k - 1) / 2 else (k - 1) * (k - 1) / 4
def w (m n k l : Nat) : Int :=
  let a : Int := (m / 3 : Nat); let b : Int := (n / 3 : Nat)
  if n % 3 = 0 then b * (k + l) - a * (k * k + l * l) - k * l + (max (bonus 0 k) (bonus 0 l) : Nat)
  else if n % 3 = 1 then b * (k + l) - a * (k * k - k + l * l) - k * l + (max (bonus 1 k) (bonus 0 l) : Nat)
  else b * (k + l) - a * (k * k - k + l * l - l) - k * l + (max (bonus 1 k) (bonus 1 l) : Nat)
end BookCrossing.Ratio
