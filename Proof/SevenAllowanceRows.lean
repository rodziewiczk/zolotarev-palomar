module

public import Proof.SevenAllowanceTable

@[expose] public section

namespace Zolotarev.Seven.Direct

set_option maxHeartbeats 0
set_option maxRecDepth 18000

theorem sample0 : area 2500000000 3000 ≤ 134160000 := by decide +kernel

theorem sample1 : area 2440000000 6000 ≤ 138270000 := by decide +kernel

theorem sample2 : area 2380000000 4000 ≤ 142980000 := by decide +kernel

theorem sample3 : area 2100000000 1000 ≤ 171510000 := by decide +kernel

theorem sample4 : area 1200000000 100 ≤ 407700000 := by decide +kernel

end Zolotarev.Seven.Direct
