import BookCrossing.Cyclic.Cluster
/-! The clusters for `m = 9`. There are 48 page functions; together with the nine gaps they form 18 clusters of 24 types. The 12 page functions of `opt2` form clusters of 6 types inside of them. -/
namespace BookCrossing.K9
open BookCrossing.Cyclic
/-- index of the page function, gap in the cluster, number of the cluster among the two with the same gap, part of the cluster -/
def opt : List Opt := [
  ⟨375, 3, 1, 1⟩, ⟨376, 3, 1, 1⟩, ⟨377, 3, 1, 1⟩, ⟨714, 6, 0, 2⟩, ⟨715, 6, 0, 2⟩, ⟨716, 6, 0, 2⟩, ⟨2941, 3, 0, 1⟩, ⟨2942, 3, 0, 1⟩,
  ⟨3618, 6, 1, 2⟩, ⟨3619, 6, 1, 2⟩, ⟨3620, 6, 1, 2⟩, ⟨5845, 0, 1, 0⟩, ⟨5846, 0, 1, 0⟩, ⟨6183, 0, 0, 0⟩, ⟨6184, 0, 0, 0⟩, ⟨6185, 0, 0, 0⟩,
  ⟨6936, 3, 1, 1⟩, ⟨6938, 3, 1, 1⟩, ⟨7275, 6, 0, 2⟩, ⟨7276, 6, 0, 2⟩, ⟨7277, 6, 0, 2⟩, ⟨9501, 3, 0, 1⟩, ⟨9502, 3, 0, 1⟩, ⟨9503, 3, 0, 1⟩,
  ⟨10179, 6, 1, 2⟩, ⟨10180, 6, 1, 2⟩, ⟨10181, 6, 1, 2⟩, ⟨12405, 0, 1, 0⟩, ⟨12406, 0, 1, 0⟩, ⟨12407, 0, 1, 0⟩, ⟨12744, 0, 0, 0⟩, ⟨12746, 0, 0, 0⟩,
  ⟨13497, 3, 1, 1⟩, ⟨13498, 3, 1, 1⟩, ⟨13499, 3, 1, 1⟩, ⟨13836, 6, 0, 2⟩, ⟨13837, 6, 0, 2⟩, ⟨16062, 3, 0, 1⟩, ⟨16063, 3, 0, 1⟩, ⟨16064, 3, 0, 1⟩,
  ⟨16740, 6, 1, 2⟩, ⟨16741, 6, 1, 2⟩, ⟨18966, 0, 1, 0⟩, ⟨18967, 0, 1, 0⟩, ⟨18968, 0, 1, 0⟩, ⟨19305, 0, 0, 0⟩, ⟨19306, 0, 0, 0⟩, ⟨19307, 0, 0, 0⟩]
/-- the types of the smaller clusters -/
def opt2 : List Opt := [
  ⟨377, 3, 1, 1⟩, ⟨715, 6, 0, 2⟩, ⟨3619, 6, 1, 2⟩, ⟨6185, 0, 0, 0⟩, ⟨7275, 6, 0, 2⟩, ⟨9503, 3, 0, 1⟩, ⟨10179, 6, 1, 2⟩, ⟨12407, 0, 1, 0⟩,
  ⟨13497, 3, 1, 1⟩, ⟨16063, 3, 0, 1⟩, ⟨18967, 0, 1, 0⟩, ⟨19305, 0, 0, 0⟩]
/-- the indices in `opt` -/
def optc : List Nat := [
  375, 376, 377, 714, 715, 716, 2941, 2942, 3618, 3619, 3620, 5845, 5846, 6183, 6184, 6185,
  6936, 6938, 7275, 7276, 7277, 9501, 9502, 9503, 10179, 10180, 10181, 12405, 12406, 12407, 12744, 12746,
  13497, 13498, 13499, 13836, 13837, 16062, 16063, 16064, 16740, 16741, 18966, 18967, 18968, 19305, 19306, 19307]
/-- the three parts of the base cluster, in the gaps 0, 3 and 6 -/
def base : List (List Nat) := [[6183, 6184, 6185, 12744, 12746, 19305, 19306, 19307], [2941, 2942, 9501, 9502, 9503, 16062, 16063, 16064], [714, 715, 716, 7275, 7276, 7277, 13836, 13837]]
/-- permutations of the pages (as words) that map the part `j` of the cluster `k` to the first part of the base cluster, at the place `3 k + j`, and their inverses -/
def fw : List (List Bool) := [[], [false, true], [true, false], [true], [true, false, true], [false]]
def bw : List (List Bool) := [[], [true, false], [false, true], [true], [true, false, true], [false]]
end BookCrossing.K9
