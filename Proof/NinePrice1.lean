module

public import Proof.SevenPriceGrid

@[expose] public section

namespace Zolotarev.Nine
open Seven.Tariff

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem ticket1 : checkedAt 6 20642000000 21228000000 125 2280214870 1040617804 889093504 = true := by decide +kernel
theorem ticket5 : checkedAt 6 22300000000 23346000000 75 2599482883 1312846549 0 = true := by decide +kernel
theorem ticket8 : checkedAt 6 24821000000 25584000000 100 2698794904 1359581032 0 = true := by decide +kernel
theorem ticket11 : checkedAt 6 26654000000 27000000000 125 2715098329 1331014579 0 = true := by decide +kernel
theorem ticket14 : checkedAt 6 27923000000 28291000000 175 2778149638 1344868429 0 = true := by decide +kernel
theorem ticket17 : checkedAt 6 28923000000 29192000000 250 2796904537 1327521421 0 = true := by decide +kernel
theorem ticket20 : checkedAt 6 29650000000 29846000000 325 2811145783 1314005962 0 = true := by decide +kernel
theorem ticket23 : checkedAt 6 30196000000 30342000000 400 2822437630 1303568236 0 = true := by decide +kernel
theorem ticket26 : checkedAt 6 30618000000 30735000000 500 2831393674 1295105950 0 = true := by decide +kernel
theorem ticket29 : checkedAt 6 30956000000 31058000000 650 2838769837 1288083457 0 = true := by decide +kernel
theorem ticket32 : checkedAt 6 31246000000 31296000000 550 2844615448 1282673797 0 = true := by decide +kernel

end Zolotarev.Nine
