import BookCrossing.K8.Small1.Sep.Cert
namespace BookCrossing.K8.Small1.Sep
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem t540 : allL (fun r => FC.sepT E S dm (E.comp dm) r) [1444, 1445] = true := by decide +kernel
theorem t541 : allL (fun r => FC.sepT E S dm (E.comp dm) r) [1446, 1447] = true := by decide +kernel
theorem t542 : allL (fun r => FC.sepT E S dm (E.comp dm) r) [1448, 1449] = true := by decide +kernel
theorem t543 : allL (fun r => FC.sepT E S dm (E.comp dm) r) [1450, 1451] = true := by decide +kernel
theorem t544 : allL (fun r => FC.sepT E S dm (E.comp dm) r) [1452, 1453] = true := by decide +kernel
theorem t545 : allL (fun r => FC.sepT E S dm (E.comp dm) r) [1454, 1455] = true := by decide +kernel
theorem t546 : allL (fun r => FC.sepT E S dm (E.comp dm) r) [1456, 1457] = true := by decide +kernel
end BookCrossing.K8.Small1.Sep
