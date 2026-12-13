module

public import Proof.SevenPriceGrid

@[expose] public section

namespace Zolotarev.Six
open Seven.Tariff

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem ticket1 : checkedAt 3 20368000000 20699000000 175 2316642194 1018948919 862199537 = true := by decide +kernel
theorem ticket6 : checkedAt 3 21398000000 21494000000 500 2323469191 1013976678 857313337 = true := by decide +kernel
theorem ticket20 : checkedAt 3 25694000000 25941000000 250 2805252362 1259590955 0 = true := by decide +kernel
theorem ticket25 : checkedAt 3 26706000000 26859000000 350 2829091502 1237319560 0 = true := by decide +kernel
theorem ticket30 : checkedAt 3 27459000000 27669000000 275 2886429594 1243380355 0 = true := by decide +kernel
theorem ticket35 : checkedAt 3 28482000000 28674000000 325 2914168703 1217112779 0 = true := by decide +kernel
theorem ticket40 : checkedAt 3 29455000000 29658000000 325 2941672539 1191450979 0 = true := by decide +kernel
theorem ticket45 : checkedAt 3 30552000000 30805000000 275 2973185105 1161834982 0 = true := by decide +kernel

end Zolotarev.Six
