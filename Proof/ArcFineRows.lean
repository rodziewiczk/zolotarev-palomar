module

public import Proof.ShortGrid

@[expose] public section

namespace Zolotarev.Short.Grid

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem fine0 : check4 2289750000 2298750000 100000000 900 14300 970 = true := by decide +kernel
theorem fine1 : check4 2298750000 2308750000 100000000 600 14300 970 = true := by decide +kernel
theorem fine2 : check4 2308750000 2317750000 100000000 480 14300 970 = true := by decide +kernel

end Zolotarev.Short.Grid
