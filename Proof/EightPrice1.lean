module

public import Proof.SevenPriceGrid

@[expose] public section

namespace Zolotarev.Eight
open Seven.Tariff

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem ticket3 : checkedAt 5 21442000000 21542000000 100 2290612815 1032474101 881569252 = true := by decide +kernel
theorem ticket6 : checkedAt 5 22300000000 23132000000 75 2614557359 1298854584 0 = true := by decide +kernel
theorem ticket11 : checkedAt 5 25315000000 25824000000 125 2727393180 1332875486 0 = true := by decide +kernel
theorem ticket16 : checkedAt 5 27000000000 27379000000 175 2791226099 1332707486 0 = true := by decide +kernel
theorem ticket21 : checkedAt 5 28515000000 28731000000 275 2821612305 1304193410 0 = true := by decide +kernel
theorem ticket26 : checkedAt 5 29467000000 29613000000 400 2842717094 1284495622 0 = true := by decide +kernel
theorem ticket31 : checkedAt 5 30145000000 30255000000 550 2858421472 1269753639 0 = true := by decide +kernel
theorem ticket36 : checkedAt 5 30660000000 30747000000 700 2870532022 1258234816 0 = true := by decide +kernel
theorem ticket41 : checkedAt 5 31073000000 31149000000 875 2880614901 1248897513 0 = true := by decide +kernel

end Zolotarev.Eight
