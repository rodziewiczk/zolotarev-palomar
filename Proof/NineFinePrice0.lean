module

public import Proof.SevenPriceGrid

@[expose] public section

namespace Zolotarev.NineFine
open Seven.Tariff

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem ticket0 : checkedAt 6 20000000000 20251000000 225 2134886308 909298693 776796373 = true := by decide +kernel
theorem ticket1 : checkedAt 6 20251000000 20489000000 275 2135341915 911313751 776373670 = true := by decide +kernel
theorem ticket2 : checkedAt 6 20489000000 20686000000 300 2135828650 912589621 775963018 = true := by decide +kernel
theorem ticket3 : checkedAt 6 20686000000 20859000000 350 2136294106 913792309 775592272 = true := by decide +kernel
theorem ticket4 : checkedAt 6 20859000000 20997000000 375 2136730054 914550748 775296976 = true := by decide +kernel
theorem ticket5 : checkedAt 6 20997000000 21000000000 225 2136730054 912742912 775000222 = true := by decide +kernel

end Zolotarev.NineFine
