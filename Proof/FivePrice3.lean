module

public import Proof.SevenPriceGrid

@[expose] public section

/-! Scale intervals for the Fourier comparison at five summands. -/

namespace Zolotarev.Five
open Seven.Tariff

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem ticket6 : checkedAt 2 21316000000 21494000000 250 2473302861 1078915400 929168555 = true := by decide +kernel
theorem ticket8 : checkedAt 2 21556000000 21560000000 200 2473302861 1067616267 921897544 = true := by decide +kernel
theorem ticket16 : checkedAt 2 23183000000 23513000000 175 2750147676 1230320359 0 = true := by decide +kernel
theorem ticket29 : checkedAt 2 26702000000 26960000000 250 2915677359 1197181883 0 = true := by decide +kernel
theorem ticket31 : checkedAt 2 27204000000 27461000000 225 2934176137 1185754287 0 = true := by decide +kernel
theorem ticket34 : checkedAt 2 28038000000 28341000000 200 2964941365 1164748121 0 = true := by decide +kernel
theorem ticket38 : checkedAt 2 29472000000 29938000000 150 3017001289 1125789281 0 = true := by decide +kernel
theorem ticket40 : checkedAt 2 30532000000 31231000000 125 3055449331 1095056841 0 = true := by decide +kernel

end Zolotarev.Five
