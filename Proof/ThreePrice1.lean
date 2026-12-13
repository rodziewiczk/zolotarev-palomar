module

public import Proof.SevenPriceGrid

@[expose] public section

namespace Zolotarev.Three
open Seven.Tariff

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem ticket2 : checkedAt 0 20604000000 20816000000 200 2701245037 1065563442 957444499 = true := by decide +kernel
theorem ticket6 : checkedAt 0 21294000000 21414000000 350 2710889979 1058296982 960522189 = true := by decide +kernel
theorem ticket10 : checkedAt 0 21704000000 21791000000 600 2719594344 1051800265 0 = true := by decide +kernel
theorem ticket15 : checkedAt 0 22106000000 22120000000 225 2759307328 1063484429 0 = true := by decide +kernel
theorem ticket17 : checkedAt 0 22378000000 22618000000 200 2835987661 1095502588 0 = true := by decide +kernel
theorem ticket21 : checkedAt 0 23299000000 23320000000 125 2856223328 1065624381 0 = true := by decide +kernel
theorem ticket24 : checkedAt 0 23810000000 24088000000 200 2881311182 1052959414 0 = true := by decide +kernel
theorem ticket29 : checkedAt 0 25549000000 26082000000 125 2945084004 993081370 0 = true := by decide +kernel
theorem ticket31 : checkedAt 0 26719000000 27690000000 100 2992027829 948825546 0 = true := by decide +kernel

end Zolotarev.Three
