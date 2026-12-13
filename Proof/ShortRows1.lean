module

public import Proof.ShortGrid

@[expose] public section

namespace Zolotarev.Short.Grid

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem row0_4 : check3 2285500000 2308400000 215 = true := by decide +kernel

theorem row0_10 : check3 2439000000 2473500000 185 = true := by decide +kernel

theorem row1_5 : check4 2433000000 2498600000 1100000000 65 8500 1110 = true := by decide +kernel

theorem row1_6 : check4 2498600000 2500000000 1100000000 65 8500 1110 = true := by decide +kernel

theorem row3_1 : check4 2288400000 2306000000 550000000 365 12600 1010 = true := by decide +kernel

end Zolotarev.Short.Grid
