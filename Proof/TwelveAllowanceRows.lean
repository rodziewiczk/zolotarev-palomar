module

public import Proof.SevenAllowanceTable

@[expose] public section

namespace Zolotarev.Twelve
open Seven.Direct

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem sample0 : areaAt 9 2500000000 375 ≤ 82345828 := by decide +kernel
theorem sample1 : areaAt 9 2460000000 600 ≤ 83188304 := by decide +kernel
theorem sample2 : areaAt 9 2420000000 775 ≤ 84496432 := by decide +kernel
theorem sample3 : areaAt 9 2380000000 675 ≤ 86248776 := by decide +kernel
theorem sample4 : areaAt 9 2300000000 275 ≤ 91225064 := by decide +kernel
theorem sample5 : areaAt 9 2160000000 100 ≤ 102977091 := by decide +kernel
theorem sample6 : areaAt 9 1850000000 50 ≤ 133373832 := by decide +kernel
theorem sample7 : areaAt 9 1200000000 25 ≤ 269495940 := by decide +kernel

end Zolotarev.Twelve
