module

public import Proof.SevenPriceGrid

@[expose] public section

namespace Zolotarev.Nine
open Seven.Tariff

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem ticket0 : checkedAt 6 20000000000 20642000000 100 2278075612 1037521333 890899882 = true := by decide +kernel
theorem ticket3 : checkedAt 6 21541000000 21560000000 75 2281438261 1029888721 884215927 = true := by decide +kernel
theorem ticket7 : checkedAt 6 24000000000 24821000000 75 2690170846 1367568874 0 = true := by decide +kernel
theorem ticket10 : checkedAt 6 26138000000 26654000000 125 2715098329 1344499411 0 = true := by decide +kernel
theorem ticket13 : checkedAt 6 27521000000 27923000000 150 2771240674 1351701505 0 = true := by decide +kernel
theorem ticket16 : checkedAt 6 28624000000 28923000000 225 2791054630 1332764743 0 = true := by decide +kernel
theorem ticket19 : checkedAt 6 29433000000 29650000000 300 2806778578 1318076032 0 = true := by decide +kernel
theorem ticket22 : checkedAt 6 30024000000 30196000000 400 2819039305 1306761706 0 = true := by decide +kernel
theorem ticket25 : checkedAt 6 30483000000 30618000000 500 2828549107 1297621141 0 = true := by decide +kernel
theorem ticket28 : checkedAt 6 30848000000 30956000000 600 2836504672 1290379741 0 = true := by decide +kernel
theorem ticket31 : checkedAt 6 31155000000 31246000000 750 2843128294 1283955673 0 = true := by decide +kernel

end Zolotarev.Nine
