module

public import Proof.SevenAllowanceTable

@[expose] public section

namespace Zolotarev.Five
open Seven.Direct

set_option maxHeartbeats 0
set_option maxRecDepth 18000

theorem sample0 : areaAt 2 2500000000 4100 ≤ 183049129 := by decide +kernel
theorem sample1 : areaAt 2 2460000000 2100 ≤ 187893233 := by decide +kernel
theorem sample2 : areaAt 2 2410000000 950 ≤ 194763866 := by decide +kernel
theorem sample3 : areaAt 2 2290000000 275 ≤ 215211542 := by decide +kernel
theorem sample4 : areaAt 2 1950000000 75 ≤ 297895163 := by decide +kernel
theorem sample5 : areaAt 2 1200000000 25 ≤ 617601758 := by decide +kernel

end Zolotarev.Five
