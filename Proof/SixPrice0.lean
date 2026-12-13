module

public import Proof.SevenPriceGrid

@[expose] public section

namespace Zolotarev.Six
open Seven.Tariff

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem ticket4 : checkedAt 3 21121000000 21277000000 325 2321605311 1015418043 858554773 = true := by decide +kernel
theorem ticket10 : checkedAt 3 22300000000 22806000000 100 2660980574 1255144784 0 = true := by decide +kernel
theorem ticket12 : checkedAt 3 23247000000 23619000000 150 2673608387 1243058355 0 = true := by decide +kernel
theorem ticket14 : checkedAt 3 23931000000 24000000000 125 2679504918 1225473397 0 = true := by decide +kernel
theorem ticket17 : checkedAt 3 24778000000 25116000000 175 2785285165 1278168442 0 = true := by decide +kernel
theorem ticket21 : checkedAt 3 25941000000 26165000000 275 2810927881 1254291178 0 = true := by decide +kernel
theorem ticket26 : checkedAt 3 26859000000 26992000000 350 2832524146 1233825689 0 = true := by decide +kernel
theorem ticket32 : checkedAt 3 27881000000 28080000000 300 2897650287 1232627173 0 = true := by decide +kernel
theorem ticket37 : checkedAt 3 28864000000 29054000000 325 2924931342 1207248715 0 = true := by decide +kernel
theorem ticket42 : checkedAt 3 29871000000 30081000000 300 2953445847 1180429529 0 = true := by decide +kernel
theorem ticket47 : checkedAt 3 31090000000 31277000000 175 2986584245 1149144661 0 = true := by decide +kernel

end Zolotarev.Six
