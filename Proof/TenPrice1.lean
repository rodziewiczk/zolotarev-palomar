module

public import Proof.SevenPriceGrid

@[expose] public section

namespace Zolotarev.Ten
open Seven.Tariff

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem ticket0 : checkedAt 7 20000000000 20714000000 100 2272480118 1038090644 895006551 = true := by decide +kernel
theorem ticket2 : checkedAt 7 21385000000 21560000000 75 2274334918 1032040814 888264208 = true := by decide +kernel
theorem ticket5 : checkedAt 7 23542000000 24000000000 50 2588047133 1300122283 0 = true := by decide +kernel
theorem ticket6 : checkedAt 7 24000000000 25039000000 75 2675132933 1381902189 0 = true := by decide +kernel
theorem ticket8 : checkedAt 7 25782000000 26502000000 100 2691419147 1366554726 0 = true := by decide +kernel
theorem ticket10 : checkedAt 7 27000000000 27653000000 125 2740559183 1380238132 0 = true := by decide +kernel
theorem ticket12 : checkedAt 7 28146000000 28602000000 150 2757088579 1365014434 0 = true := by decide +kernel
theorem ticket14 : checkedAt 7 29011000000 29375000000 200 2771256045 1351640372 0 = true := by decide +kernel
theorem ticket16 : checkedAt 7 29697000000 29982000000 250 2783169265 1340382707 0 = true := by decide +kernel
theorem ticket18 : checkedAt 7 30235000000 30460000000 300 2793039616 1331240578 0 = true := by decide +kernel
theorem ticket20 : checkedAt 7 30660000000 30851000000 375 2801041140 1323484843 0 = true := by decide +kernel
theorem ticket22 : checkedAt 7 31021000000 31180000000 450 2808007286 1316858666 0 = true := by decide +kernel
theorem ticket24 : checkedAt 7 31297000000 31300000000 275 2810908205 1310388712 0 = true := by decide +kernel

end Zolotarev.Ten
