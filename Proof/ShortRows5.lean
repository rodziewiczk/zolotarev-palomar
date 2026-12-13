module

public import Proof.ShortGrid

@[expose] public section

namespace Zolotarev.Short.Grid

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem row0_0 : check3 2197000000 2219000000 185 = true := by decide +kernel

theorem row0_6 : check3 2331900000 2356700000 215 = true := by decide +kernel

theorem row1_1 : check4 2179700000 2225400000 1100000000 125 8500 1110 = true := by decide +kernel

theorem row3_0 : check4 2275000000 2288400000 550000000 445 12600 1010 = true := by decide +kernel

end Zolotarev.Short.Grid
