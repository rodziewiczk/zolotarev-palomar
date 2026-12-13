module

public import Proof.SevenAllowanceTable

@[expose] public section

namespace Zolotarev.Sixteen
open Seven.Direct

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem sample0 : areaAt 13 2500000000 350 ≤ 62728805 := by decide +kernel
theorem sample1 : areaAt 13 2460000000 550 ≤ 63256760 := by decide +kernel
theorem sample2 : areaAt 13 2420000000 675 ≤ 64211358 := by decide +kernel
theorem sample3 : areaAt 13 2380000000 600 ≤ 65502731 := by decide +kernel
theorem sample4 : areaAt 13 2300000000 250 ≤ 69389482 := by decide +kernel
theorem sample5 : areaAt 13 2160000000 100 ≤ 78139540 := by decide +kernel
theorem sample6 : areaAt 13 1850000000 25 ≤ 116277744 := by decide +kernel
theorem sample7 : areaAt 13 1200000000 25 ≤ 195176322 := by decide +kernel

end Zolotarev.Sixteen
