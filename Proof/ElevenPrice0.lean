module

public import Proof.SevenPriceGrid

@[expose] public section

namespace Zolotarev.Eleven
open Seven.Tariff

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem ticket0 : checkedAt 8 20000000000 20770000000 100 2268282071 1037480243 898105544 = true := by decide +kernel
theorem ticket1 : checkedAt 8 20770000000 21396000000 100 2269613271 1040723475 897105807 = true := by decide +kernel
theorem ticket2 : checkedAt 8 21396000000 21560000000 75 2269613271 1014172096 875343462 = true := by decide +kernel
theorem ticket3 : checkedAt 8 21560000000 22300000000 50 2457803248 1212889142 0 = true := by decide +kernel
theorem ticket4 : checkedAt 8 22300000000 23719000000 75 2579059844 1332258790 0 = true := by decide +kernel
theorem ticket5 : checkedAt 8 23719000000 24000000000 50 2579059844 1239425782 0 = true := by decide +kernel
theorem ticket6 : checkedAt 8 24000000000 25244000000 75 2662908496 1393201774 0 = true := by decide +kernel
theorem ticket7 : checkedAt 8 25244000000 26140000000 75 2671949983 1384674841 0 = true := by decide +kernel
theorem ticket8 : checkedAt 8 26140000000 26977000000 100 2679784531 1377310498 0 = true := by decide +kernel
theorem ticket9 : checkedAt 8 26977000000 27000000000 50 2684611232 1369323137 0 = true := by decide +kernel
theorem ticket10 : checkedAt 8 27000000000 27749000000 100 2722571866 1397448778 0 = true := by decide +kernel
theorem ticket11 : checkedAt 8 27749000000 28424000000 125 2731665999 1388640931 0 = true := by decide +kernel
theorem ticket12 : checkedAt 8 28424000000 28934000000 125 2740238688 1380763151 0 = true := by decide +kernel
theorem ticket13 : checkedAt 8 28934000000 29404000000 150 2747677764 1373755073 0 = true := by decide +kernel
theorem ticket14 : checkedAt 8 29404000000 29825000000 175 2754739495 1366985855 0 = true := by decide +kernel
theorem ticket15 : checkedAt 8 29825000000 30198000000 200 2761367548 1360763671 0 = true := by decide +kernel
theorem ticket16 : checkedAt 8 30198000000 30527000000 225 2767425078 1355087052 0 = true := by decide +kernel
theorem ticket17 : checkedAt 8 30527000000 30817000000 250 2772911972 1349954751 0 = true := by decide +kernel
theorem ticket18 : checkedAt 8 30817000000 31073000000 275 2777864851 1345339028 0 = true := by decide +kernel
theorem ticket19 : checkedAt 8 31073000000 31299000000 300 2782213854 1341115346 0 = true := by decide +kernel
theorem ticket20 : checkedAt 8 31299000000 31300000000 175 2782213854 1335214493 0 = true := by decide +kernel

end Zolotarev.Eleven
