module

public import Proof.SevenPriceGrid

@[expose] public section

namespace Zolotarev.Seventeen
open Seven.Tariff

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem ticket0 : checkedAt 14 20000000000 20928000000 100 2255331274 1027332711 907520456 = true := by decide +kernel
theorem ticket1 : checkedAt 14 20928000000 21546000000 75 2255711247 1029495428 907348733 = true := by decide +kernel
theorem ticket2 : checkedAt 14 21546000000 21560000000 50 2255711247 1015956419 898428192 = true := by decide +kernel
theorem ticket3 : checkedAt 14 21560000000 22300000000 50 2364334378 1141194796 0 = true := by decide +kernel
theorem ticket4 : checkedAt 14 22300000000 24000000000 50 2555714374 1349110536 0 = true := by decide +kernel
theorem ticket5 : checkedAt 14 24000000000 25764000000 50 2629500116 1424889243 0 = true := by decide +kernel
theorem ticket6 : checkedAt 14 25764000000 27000000000 50 2629500116 1390482219 0 = true := by decide +kernel
theorem ticket7 : checkedAt 14 27000000000 28670000000 75 2666247587 1450113578 0 = true := by decide +kernel
theorem ticket8 : checkedAt 14 28670000000 29922000000 75 2675095908 1441731692 0 = true := by decide +kernel
theorem ticket9 : checkedAt 14 29922000000 30855000000 75 2683416904 1434241494 0 = true := by decide +kernel
theorem ticket10 : checkedAt 14 30855000000 31300000000 75 2683416904 1384058066 0 = true := by decide +kernel

end Zolotarev.Seventeen
