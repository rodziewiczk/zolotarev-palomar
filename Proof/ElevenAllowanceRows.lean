module

public import Proof.SevenAllowanceTable

@[expose] public section

namespace Zolotarev.Eleven
open Seven.Direct

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem sample0 : areaAt 8 2500000000 400 ≤ 89286513 := by decide +kernel
theorem sample1 : areaAt 8 2460000000 650 ≤ 90268610 := by decide +kernel
theorem sample2 : areaAt 8 2420000000 800 ≤ 91782686 := by decide +kernel
theorem sample3 : areaAt 8 2380000000 700 ≤ 93700702 := by decide +kernel
theorem sample4 : areaAt 8 2300000000 300 ≤ 98945432 := by decide +kernel
theorem sample5 : areaAt 8 2160000000 100 ≤ 112014718 := by decide +kernel
theorem sample6 : areaAt 8 1850000000 50 ≤ 145783711 := by decide +kernel
theorem sample7 : areaAt 8 1200000000 25 ≤ 296651994 := by decide +kernel

end Zolotarev.Eleven
