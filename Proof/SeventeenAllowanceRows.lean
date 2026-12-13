module

public import Proof.SevenAllowanceTable

@[expose] public section

namespace Zolotarev.Seventeen
open Seven.Direct

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem sample0 : areaAt 14 2500000000 350 ≤ 59194720 := by decide +kernel
theorem sample1 : areaAt 14 2460000000 525 ≤ 59720985 := by decide +kernel
theorem sample2 : areaAt 14 2420000000 650 ≤ 60595165 := by decide +kernel
theorem sample3 : areaAt 14 2380000000 575 ≤ 61817189 := by decide +kernel
theorem sample4 : areaAt 14 2300000000 250 ≤ 65454907 := by decide +kernel
theorem sample5 : areaAt 14 2160000000 100 ≤ 73743091 := by decide +kernel
theorem sample6 : areaAt 14 1850000000 25 ≤ 109890896 := by decide +kernel
theorem sample7 : areaAt 14 1200000000 25 ≤ 182434349 := by decide +kernel

end Zolotarev.Seventeen
