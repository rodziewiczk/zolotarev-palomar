module

public import Proof.SevenAllowanceTable

@[expose] public section

namespace Zolotarev.Eighteen
open Seven.Direct

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem sample0 : areaAt 15 2500000000 325 ≤ 56154411 := by decide +kernel
theorem sample1 : areaAt 15 2460000000 500 ≤ 56572430 := by decide +kernel
theorem sample2 : areaAt 15 2420000000 625 ≤ 57372871 := by decide +kernel
theorem sample3 : areaAt 15 2380000000 550 ≤ 58535297 := by decide +kernel
theorem sample4 : areaAt 15 2300000000 250 ≤ 61947416 := by decide +kernel
theorem sample5 : areaAt 15 2160000000 100 ≤ 69828636 := by decide +kernel
theorem sample6 : areaAt 15 1850000000 25 ≤ 104243914 := by decide +kernel
theorem sample7 : areaAt 15 1200000000 25 ≤ 171277761 := by decide +kernel

end Zolotarev.Eighteen
