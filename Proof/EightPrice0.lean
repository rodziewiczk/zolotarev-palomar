module

public import Proof.SevenPriceGrid

@[expose] public section

namespace Zolotarev.Eight
open Seven.Tariff

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem ticket4 : checkedAt 5 21542000000 21560000000 100 2290612815 1021953102 872252015 = true := by decide +kernel
theorem ticket7 : checkedAt 5 23132000000 23868000000 100 2621166494 1292685344 0 = true := by decide +kernel
theorem ticket12 : checkedAt 5 25824000000 26274000000 150 2735276235 1325384724 0 = true := by decide +kernel
theorem ticket17 : checkedAt 5 27379000000 27721000000 200 2798575495 1325821306 0 = true := by decide +kernel
theorem ticket22 : checkedAt 5 28731000000 28931000000 300 2826363499 1299839969 0 = true := by decide +kernel
theorem ticket27 : checkedAt 5 29613000000 29757000000 450 2846061823 1281174417 0 = true := by decide +kernel
theorem ticket32 : checkedAt 5 30255000000 30363000000 600 2860981968 1267207101 0 = true := by decide +kernel
theorem ticket37 : checkedAt 5 30747000000 30833000000 750 2872629151 1256218073 0 = true := by decide +kernel
theorem ticket42 : checkedAt 5 31149000000 31226000000 950 2882497222 1247095943 0 = true := by decide +kernel

end Zolotarev.Eight
