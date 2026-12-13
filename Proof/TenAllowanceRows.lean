module

public import Proof.SevenAllowanceTable

@[expose] public section

namespace Zolotarev.Ten
open Seven.Direct

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem sample0 : areaAt 7 2500000000 400 ≤ 97671782 := by decide +kernel
theorem sample1 : areaAt 7 2460000000 675 ≤ 98754200 := by decide +kernel
theorem sample2 : areaAt 7 2420000000 850 ≤ 100438734 := by decide +kernel
theorem sample3 : areaAt 7 2380000000 725 ≤ 102592187 := by decide +kernel
theorem sample4 : areaAt 7 2300000000 300 ≤ 108434528 := by decide +kernel
theorem sample5 : areaAt 7 2160000000 100 ≤ 122894963 := by decide +kernel
theorem sample6 : areaAt 7 1850000000 50 ≤ 160951747 := by decide +kernel
theorem sample7 : areaAt 7 1200000000 25 ≤ 328832252 := by decide +kernel

end Zolotarev.Ten
