module

public import Proof.SevenAllowanceTable

@[expose] public section

namespace Zolotarev.Eight
open Seven.Direct

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem sample0 : areaAt 5 2500000000 475 ≤ 119997117 := by decide +kernel
theorem sample1 : areaAt 5 2460000000 775 ≤ 121680125 := by decide +kernel
theorem sample2 : areaAt 5 2420000000 950 ≤ 123972616 := by decide +kernel
theorem sample3 : areaAt 5 2380000000 825 ≤ 126744531 := by decide +kernel
theorem sample4 : areaAt 5 2300000000 350 ≤ 133988983 := by decide +kernel
theorem sample5 : areaAt 5 2160000000 125 ≤ 151028136 := by decide +kernel
theorem sample6 : areaAt 5 1850000000 50 ≤ 204009197 := by decide +kernel
theorem sample7 : areaAt 5 1200000000 25 ≤ 413179384 := by decide +kernel

end Zolotarev.Eight
