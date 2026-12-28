import BookCrossing.K8.Small.E21.Cert
namespace BookCrossing.K8.Small.E21
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d0 : E.deadT [(28, 1, 449526654), (30, 1, 458147644), (32, 1, 465611130), (34, 1, 471886570), (36, 1, 477253561), (38, 1, 482055607), (40, 1, 486219734)] [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] = true := by decide +kernel
theorem d1 : E.deadT [(28, 1, 449526654), (30, 1, 458147644), (32, 1, 465611130), (34, 1, 471886570), (36, 1, 477253561), (38, 1, 482055607), (40, 1, 486219734)] [10, 11, 12, 13, 14, 15, 16, 17, 18, 19] = true := by decide +kernel
theorem d2 : E.deadT [(28, 1, 449526654), (30, 1, 458147644), (32, 1, 465611130), (34, 1, 471886570), (36, 1, 477253561), (38, 1, 482055607), (40, 1, 486219734)] [20, 21, 22, 23, 24, 25, 26, 27, 28, 29] = true := by decide +kernel
theorem d3 : E.deadT [(28, 1, 449526654), (30, 1, 458147644), (32, 1, 465611130), (34, 1, 471886570), (36, 1, 477253561), (38, 1, 482055607), (40, 1, 486219734)] [30, 31, 32, 33, 34, 35, 36, 37, 38, 39] = true := by decide +kernel
end BookCrossing.K8.Small.E21
