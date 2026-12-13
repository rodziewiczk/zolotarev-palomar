module

public import Proof.SevenPriceGrid

@[expose] public section

namespace Zolotarev.Three
open Seven.Tariff

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem ticket3 : checkedAt 0 20816000000 20990000000 225 2703256961 1063900563 959088841 = true := by decide +kernel
theorem ticket7 : checkedAt 0 21414000000 21516000000 375 2713019366 1056709855 960869882 = true := by decide +kernel
theorem ticket11 : checkedAt 0 21791000000 21849000000 500 2720829514 1050773900 0 = true := by decide +kernel
theorem ticket14 : checkedAt 0 21983000000 22106000000 375 2759307328 1066507905 0 = true := by decide +kernel
theorem ticket20 : checkedAt 0 23072000000 23299000000 200 2856223328 1076348578 0 = true := by decide +kernel
theorem ticket25 : checkedAt 0 24088000000 24368000000 175 2890448780 1044400548 0 = true := by decide +kernel
theorem ticket27 : checkedAt 0 24696000000 25094000000 175 2913586597 1022513100 0 = true := by decide +kernel
theorem ticket33 : checkedAt 0 29115000000 31300000000 50 3070526725 859786446 0 = true := by decide +kernel

end Zolotarev.Three
