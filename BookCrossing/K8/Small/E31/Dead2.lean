import BookCrossing.K8.Small.E31.Cert
namespace BookCrossing.K8.Small.E31
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d8 : E.deadT [(58, 1, 498202396), (60, 1, 499668048)] [131, 133, 135, 136, 143, 144, 145, 146, 147, 148] = true := by decide +kernel
theorem d9 : E.deadT [(58, 1, 498202396), (60, 1, 499668048)] [149, 151, 153, 154, 155, 157, 159, 167, 168, 172] = true := by decide +kernel
theorem d10 : E.deadT [(58, 1, 498202396), (60, 1, 499668048)] [174, 175, 178, 179, 182, 185, 186, 187, 189, 193] = true := by decide +kernel
theorem d11 : E.deadT [(58, 1, 498202396), (60, 1, 499668048)] [194, 195, 198, 203, 206, 207, 213, 216] = true := by decide +kernel
end BookCrossing.K8.Small.E31
