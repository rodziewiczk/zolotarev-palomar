module

public import Proof.ShortGrid

@[expose] public section

namespace Zolotarev.Short.Grid

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem row0_3 : check3 2262800000 2285500000 215 = true := by decide +kernel

theorem row0_9 : check3 2409500000 2439000000 185 = true := by decide +kernel

theorem row1_4 : check4 2341700000 2433000000 1100000000 85 8500 1110 = true := by decide +kernel

theorem row2_1 : check4 2294600000 2318700000 1100000000 215 10400 1030 = true := by decide +kernel

theorem row3_4 : check4 2352900000 2379000000 550000000 155 12600 1010 = true := by decide +kernel

end Zolotarev.Short.Grid
