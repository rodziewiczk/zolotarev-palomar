module

public import Proof.SevenPriceGrid

@[expose] public section

namespace Zolotarev.Eighteen
open Seven.Tariff

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem ticket0 : checkedAt 15 20000000000 20939000000 100 2254065541 1025620568 908430313 = true := by decide +kernel
theorem ticket1 : checkedAt 15 20939000000 21560000000 75 2254065541 1026104572 906779798 = true := by decide +kernel
theorem ticket2 : checkedAt 15 21560000000 22300000000 50 2358613478 1136077158 0 = true := by decide +kernel
theorem ticket3 : checkedAt 15 22300000000 24000000000 50 2541302366 1336661700 0 = true := by decide +kernel
theorem ticket4 : checkedAt 15 24000000000 25870000000 50 2626648667 1427487257 0 = true := by decide +kernel
theorem ticket5 : checkedAt 15 25870000000 27000000000 50 2626648667 1350562708 0 = true := by decide +kernel
theorem ticket6 : checkedAt 15 27000000000 28376000000 50 2664241361 1452141619 0 = true := by decide +kernel
theorem ticket7 : checkedAt 15 28376000000 29869000000 75 2667676093 1448815491 0 = true := by decide +kernel
theorem ticket8 : checkedAt 15 29869000000 30987000000 75 2676136797 1440908180 0 = true := by decide +kernel
theorem ticket9 : checkedAt 15 30987000000 31300000000 50 2676136797 1424082309 0 = true := by decide +kernel

end Zolotarev.Eighteen
