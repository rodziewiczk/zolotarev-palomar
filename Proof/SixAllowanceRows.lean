module

public import Proof.SevenAllowanceTable

@[expose] public section

namespace Zolotarev.Six
open Seven.Direct

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem sample0 : areaAt 3 2500000000 850 ≤ 155674138 := by decide +kernel
theorem sample1 : areaAt 3 2420000000 3300 ≤ 161878009 := by decide +kernel
theorem sample2 : areaAt 3 2350000000 2000 ≤ 169086842 := by decide +kernel
theorem sample3 : areaAt 3 2230000000 525 ≤ 184658040 := by decide +kernel
theorem sample4 : areaAt 3 1950000000 125 ≤ 237376975 := by decide +kernel
theorem sample5 : areaAt 3 1200000000 25 ≤ 535791749 := by decide +kernel

end Zolotarev.Six
