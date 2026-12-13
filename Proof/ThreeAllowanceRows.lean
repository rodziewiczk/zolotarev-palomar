module

public import Proof.SevenAllowanceTable

@[expose] public section

namespace Zolotarev.Three
open Seven.Direct

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem sample0 : areaAt 0 2500000000 600 ≤ 296067393 := by decide +kernel
theorem sample1 : areaAt 0 2450000000 1100 ≤ 306680564 := by decide +kernel
theorem sample2 : areaAt 0 2410000000 1400 ≤ 316443865 := by decide +kernel
theorem sample3 : areaAt 0 2370000000 1300 ≤ 327100042 := by decide +kernel
theorem sample4 : areaAt 0 2330000000 875 ≤ 338806489 := by decide +kernel
theorem sample5 : areaAt 0 2290000000 575 ≤ 351355475 := by decide +kernel
theorem sample6 : areaAt 0 2230000000 325 ≤ 371817660 := by decide +kernel
theorem sample7 : areaAt 0 2150000000 175 ≤ 402217566 := by decide +kernel
theorem sample8 : areaAt 0 2000000000 75 ≤ 468862620 := by decide +kernel
theorem sample9 : areaAt 0 1730000000 50 ≤ 580820126 := by decide +kernel
theorem sample10 : areaAt 0 1200000000 25 ≤ 840721253 := by decide +kernel

end Zolotarev.Three
