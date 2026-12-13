module

public import Proof.SevenAllowanceTable

@[expose] public section

namespace Zolotarev.Thirteen
open Seven.Direct

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem sample0 : areaAt 10 2500000000 375 ≤ 76327366 := by decide +kernel
theorem sample1 : areaAt 10 2460000000 600 ≤ 77076817 := by decide +kernel
theorem sample2 : areaAt 10 2420000000 725 ≤ 78323219 := by decide +kernel
theorem sample3 : areaAt 10 2380000000 650 ≤ 79911171 := by decide +kernel
theorem sample4 : areaAt 10 2300000000 275 ≤ 84473219 := by decide +kernel
theorem sample5 : areaAt 10 2160000000 100 ≤ 95339527 := by decide +kernel
theorem sample6 : areaAt 10 1850000000 25 ≤ 141776988 := by decide +kernel
theorem sample7 : areaAt 10 1200000000 25 ≤ 246440680 := by decide +kernel

end Zolotarev.Thirteen
