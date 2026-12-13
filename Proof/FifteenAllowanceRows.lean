module

public import Proof.SevenAllowanceTable

@[expose] public section

namespace Zolotarev.Fifteen
open Seven.Direct

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem sample0 : areaAt 12 2500000000 350 ≤ 66715640 := by decide +kernel
theorem sample1 : areaAt 12 2460000000 550 ≤ 67299397 := by decide +kernel
theorem sample2 : areaAt 12 2420000000 675 ≤ 68328233 := by decide +kernel
theorem sample3 : areaAt 12 2380000000 625 ≤ 69669543 := by decide +kernel
theorem sample4 : areaAt 12 2300000000 275 ≤ 73610775 := by decide +kernel
theorem sample5 : areaAt 12 2160000000 100 ≤ 83114515 := by decide +kernel
theorem sample6 : areaAt 12 1850000000 25 ≤ 123566730 := by decide +kernel
theorem sample7 : areaAt 12 1200000000 25 ≤ 209817812 := by decide +kernel

end Zolotarev.Fifteen
