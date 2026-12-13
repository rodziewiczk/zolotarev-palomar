module

public import Proof.SevenPriceGrid

@[expose] public section

namespace Zolotarev.Fourteen
open Seven.Tariff

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem ticket0 : checkedAt 11 20000000000 20875000000 100 2260160803 1032728633 903973717 = true := by decide +kernel
theorem ticket1 : checkedAt 11 20875000000 21427000000 75 2260840730 1034166642 903557319 = true := by decide +kernel
theorem ticket2 : checkedAt 11 21427000000 21560000000 75 2260840730 978327771 853180235 = true := by decide +kernel
theorem ticket3 : checkedAt 11 21560000000 22300000000 50 2393089681 1165437973 0 = true := by decide +kernel
theorem ticket4 : checkedAt 11 22300000000 23746000000 50 2566241047 1344392085 0 = true := by decide +kernel
theorem ticket5 : checkedAt 11 23746000000 24000000000 50 2566241047 1161899035 0 = true := by decide +kernel
theorem ticket6 : checkedAt 11 24000000000 25378000000 50 2641980648 1413170299 0 = true := by decide +kernel
theorem ticket7 : checkedAt 11 25378000000 26811000000 75 2645177232 1410223976 0 = true := by decide +kernel
theorem ticket8 : checkedAt 11 26811000000 27000000000 50 2645177232 1308863222 0 = true := by decide +kernel
theorem ticket9 : checkedAt 11 27000000000 28148000000 75 2686934308 1430961289 0 = true := by decide +kernel
theorem ticket10 : checkedAt 11 28148000000 28994000000 75 2695551330 1422764402 0 = true := by decide +kernel
theorem ticket11 : checkedAt 11 28994000000 29832000000 100 2703087346 1415538895 0 = true := by decide +kernel
theorem ticket12 : checkedAt 11 29832000000 30588000000 125 2711811271 1407468956 0 = true := by decide +kernel
theorem ticket13 : checkedAt 11 30588000000 31159000000 125 2719957540 1399834441 0 = true := by decide +kernel
theorem ticket14 : checkedAt 11 31159000000 31300000000 100 2719957540 1368450549 0 = true := by decide +kernel

end Zolotarev.Fourteen
