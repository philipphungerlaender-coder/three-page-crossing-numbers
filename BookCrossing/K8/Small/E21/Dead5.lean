import BookCrossing.K8.Small.E21.Cert
namespace BookCrossing.K8.Small.E21
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d20 : E.deadT [(28, 1, 449526654), (30, 1, 458147644), (32, 1, 465611130), (34, 1, 471886570), (36, 1, 477253561), (38, 1, 482055607), (40, 1, 486219734)] [200, 201, 202, 203, 204, 205, 206, 207, 208, 209] = true := by decide +kernel
theorem d21 : E.deadT [(28, 1, 449526654), (30, 1, 458147644), (32, 1, 465611130), (34, 1, 471886570), (36, 1, 477253561), (38, 1, 482055607), (40, 1, 486219734)] [210, 211, 212, 213, 214, 215, 216] = true := by decide +kernel
end BookCrossing.K8.Small.E21
