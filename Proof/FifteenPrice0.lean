module

public import Proof.SevenPriceGrid

@[expose] public section

namespace Zolotarev.Fifteen
open Seven.Tariff

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem ticket0 : checkedAt 12 20000000000 20897000000 100 2258370362 1030952931 905364405 = true := by decide +kernel
theorem ticket1 : checkedAt 12 20897000000 21476000000 75 2258917158 1032709999 905029438 = true := by decide +kernel
theorem ticket2 : checkedAt 12 21476000000 21560000000 75 2258917158 964937972 844252484 = true := by decide +kernel
theorem ticket3 : checkedAt 12 21560000000 22300000000 50 2380969197 1155512549 0 = true := by decide +kernel
theorem ticket4 : checkedAt 12 22300000000 23846000000 50 2562808983 1347286084 0 = true := by decide +kernel
theorem ticket5 : checkedAt 12 23846000000 24000000000 50 2562808983 1130041250 0 = true := by decide +kernel
theorem ticket6 : checkedAt 12 24000000000 25518000000 50 2636840696 1417694729 0 = true := by decide +kernel
theorem ticket7 : checkedAt 12 25518000000 26668000000 50 2642032798 1412983791 0 = true := by decide +kernel
theorem ticket8 : checkedAt 12 26668000000 27000000000 50 2642032798 1302504769 0 = true := by decide +kernel
theorem ticket9 : checkedAt 12 27000000000 28331000000 75 2678913929 1438518773 0 = true := by decide +kernel
theorem ticket10 : checkedAt 12 28331000000 29316000000 75 2687796682 1430057850 0 = true := by decide +kernel
theorem ticket11 : checkedAt 12 29316000000 30263000000 100 2695666708 1422671312 0 = true := by decide +kernel
theorem ticket12 : checkedAt 12 30263000000 30970000000 100 2704180215 1414575847 0 = true := by decide +kernel
theorem ticket13 : checkedAt 12 30970000000 31278000000 75 2710421485 1408863452 0 = true := by decide +kernel
theorem ticket14 : checkedAt 12 31278000000 31300000000 75 2710421485 1371277748 0 = true := by decide +kernel

end Zolotarev.Fifteen
