module

public import Proof.SevenPriceGrid

@[expose] public section

namespace Zolotarev.Six
open Seven.Tariff

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem ticket0 : checkedAt 3 20000000000 20368000000 125 2313173258 1019280136 864634864 = true := by decide +kernel
theorem ticket5 : checkedAt 3 21277000000 21398000000 400 2322675845 1014638121 857899772 = true := by decide +kernel
theorem ticket15 : checkedAt 3 24000000000 24404000000 125 2769816253 1292758749 0 = true := by decide +kernel
theorem ticket18 : checkedAt 3 25116000000 25420000000 200 2792412556 1271487147 0 = true := by decide +kernel
theorem ticket22 : checkedAt 3 26165000000 26369000000 300 2816120861 1249347454 0 = true := by decide +kernel
theorem ticket27 : checkedAt 3 26992000000 27000000000 225 2832524146 1229472385 0 = true := by decide +kernel
theorem ticket31 : checkedAt 3 27669000000 27881000000 300 2892182735 1237915599 0 = true := by decide +kernel
theorem ticket36 : checkedAt 3 28674000000 28864000000 325 2919570852 1212190693 0 = true := by decide +kernel
theorem ticket41 : checkedAt 3 29658000000 29871000000 325 2947588912 1185959659 0 = true := by decide +kernel
theorem ticket46 : checkedAt 3 30805000000 31090000000 275 2980829974 1154705774 0 = true := by decide +kernel

end Zolotarev.Six
