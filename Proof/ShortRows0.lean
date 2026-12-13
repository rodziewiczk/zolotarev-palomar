module

public import Proof.ShortGrid

@[expose] public section

namespace Zolotarev.Short.Grid

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem row0_5 : check3 2308400000 2331900000 215 = true := by decide +kernel

theorem row0_11 : check3 2473500000 2500000000 125 = true := by decide +kernel

theorem row1_0 : check4 2139000000 2179700000 1100000000 155 8500 1110 = true := by decide +kernel

theorem row2_3 : check4 2349500000 2379000000 1100000000 125 10400 1030 = true := by decide +kernel

theorem row3_2 : check4 2306000000 2326100000 550000000 255 12600 1010 = true := by decide +kernel

end Zolotarev.Short.Grid
