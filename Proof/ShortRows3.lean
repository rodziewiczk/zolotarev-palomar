module

public import Proof.ShortGrid

@[expose] public section

namespace Zolotarev.Short.Grid

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem row0_2 : check3 2239700000 2262800000 215 = true := by decide +kernel

theorem row0_8 : check3 2383500000 2409500000 185 = true := by decide +kernel

theorem row1_3 : check4 2279200000 2341700000 1100000000 85 8500 1110 = true := by decide +kernel

theorem row2_0 : check4 2275000000 2294600000 1100000000 255 10400 1030 = true := by decide +kernel

end Zolotarev.Short.Grid
