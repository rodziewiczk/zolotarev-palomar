module

public import Proof.SevenPriceGrid

@[expose] public section

namespace Zolotarev.Six
open Seven.Tariff

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem ticket2 : checkedAt 3 20699000000 20933000000 200 2318487416 1017033915 860657856 = true := by decide +kernel
theorem ticket7 : checkedAt 3 21494000000 21560000000 550 2323837798 1013209897 856918303 = true := by decide +kernel
theorem ticket23 : checkedAt 3 26369000000 26543000000 300 2820834096 1245113974 0 = true := by decide +kernel
theorem ticket28 : checkedAt 3 27000000000 27230000000 250 2874309132 1254588453 0 = true := by decide +kernel
theorem ticket33 : checkedAt 3 28080000000 28285000000 325 2903424808 1227445684 0 = true := by decide +kernel
theorem ticket38 : checkedAt 3 29054000000 29259000000 350 2930538560 1201953166 0 = true := by decide +kernel
theorem ticket43 : checkedAt 3 30081000000 30306000000 300 2959464234 1174559466 0 = true := by decide +kernel
theorem ticket48 : checkedAt 3 31277000000 31300000000 125 2986584245 1143881106 0 = true := by decide +kernel

end Zolotarev.Six
