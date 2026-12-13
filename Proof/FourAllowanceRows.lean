module

public import Proof.SevenAllowanceTable

@[expose] public section

namespace Zolotarev.Four
open Seven.Direct

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem sample0 : areaAt 1 2500000000 375 ≤ 228801719 := by decide +kernel
theorem sample1 : areaAt 1 2430000000 775 ≤ 238129111 := by decide +kernel
theorem sample2 : areaAt 1 2380000000 1025 ≤ 246531390 := by decide +kernel
theorem sample3 : areaAt 1 2330000000 1000 ≤ 256090366 := by decide +kernel
theorem sample4 : areaAt 1 2280000000 750 ≤ 266798985 := by decide +kernel
theorem sample5 : areaAt 1 2200000000 425 ≤ 286132938 := by decide +kernel
theorem sample6 : areaAt 1 2060000000 175 ≤ 327051432 := by decide +kernel
theorem sample7 : areaAt 1 1800000000 100 ≤ 412576347 := by decide +kernel
theorem sample8 : areaAt 1 1200000000 25 ≤ 717701670 := by decide +kernel

end Zolotarev.Four
