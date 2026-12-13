module

public import Proof.SevenAllowanceTable

@[expose] public section

namespace Zolotarev.Nine
open Seven.Direct

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem sample0 : areaAt 6 2500000000 650 ≤ 107045219 := by decide +kernel
theorem sample1 : areaAt 6 2460000000 1600 ≤ 108386031 := by decide +kernel
theorem sample2 : areaAt 6 2420000000 2650 ≤ 110342645 := by decide +kernel
theorem sample3 : areaAt 6 2380000000 1675 ≤ 112780189 := by decide +kernel
theorem sample4 : areaAt 6 2300000000 425 ≤ 119146738 := by decide +kernel
theorem sample5 : areaAt 6 2160000000 125 ≤ 134345896 := by decide +kernel
theorem sample6 : areaAt 6 1850000000 50 ≤ 179871912 := by decide +kernel
theorem sample7 : areaAt 6 1200000000 25 ≤ 367191877 := by decide +kernel

end Zolotarev.Nine
