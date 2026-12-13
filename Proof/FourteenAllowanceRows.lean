module

public import Proof.SevenAllowanceTable

@[expose] public section

namespace Zolotarev.Fourteen
open Seven.Direct

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem sample0 : areaAt 11 2500000000 550 ≤ 70623992 := by decide +kernel
theorem sample1 : areaAt 11 2460000000 1325 ≤ 71254291 := by decide +kernel
theorem sample2 : areaAt 11 2420000000 2175 ≤ 72388129 := by decide +kernel
theorem sample3 : areaAt 11 2380000000 1400 ≤ 73907180 := by decide +kernel
theorem sample4 : areaAt 11 2300000000 375 ≤ 78042179 := by decide +kernel
theorem sample5 : areaAt 11 2160000000 100 ≤ 88792901 := by decide +kernel
theorem sample6 : areaAt 11 1850000000 25 ≤ 131971336 := by decide +kernel
theorem sample7 : areaAt 11 1200000000 25 ≤ 226746190 := by decide +kernel

end Zolotarev.Fourteen
