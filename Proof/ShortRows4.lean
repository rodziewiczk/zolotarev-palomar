module

public import Proof.ShortGrid

@[expose] public section

namespace Zolotarev.Short.Grid

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem row0_1 : check3 2219000000 2239700000 185 = true := by decide +kernel

theorem row0_7 : check3 2356700000 2383500000 215 = true := by decide +kernel

theorem row1_2 : check4 2225400000 2279200000 1100000000 105 8500 1110 = true := by decide +kernel

theorem row2_2 : check4 2318700000 2349500000 1100000000 185 10400 1030 = true := by decide +kernel

theorem row3_3 : check4 2326100000 2352900000 550000000 215 12600 1010 = true := by decide +kernel

end Zolotarev.Short.Grid
