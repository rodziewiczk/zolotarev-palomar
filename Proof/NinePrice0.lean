module

public import Proof.SevenPriceGrid

@[expose] public section

namespace Zolotarev.Nine
open Seven.Tariff

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem ticket2 : checkedAt 6 21228000000 21541000000 100 2281438261 1038316096 888130141 = true := by decide +kernel
theorem ticket4 : checkedAt 6 21560000000 22300000000 50 2544666988 1266512566 0 = true := by decide +kernel
theorem ticket6 : checkedAt 6 23346000000 24000000000 75 2599482883 1289211415 0 = true := by decide +kernel
theorem ticket9 : checkedAt 6 25584000000 26138000000 100 2707519948 1351605205 0 = true := by decide +kernel
theorem ticket12 : checkedAt 6 27000000000 27521000000 150 2763241561 1359244168 0 = true := by decide +kernel
theorem ticket15 : checkedAt 6 28291000000 28624000000 200 2784901315 1338627586 0 = true := by decide +kernel
theorem ticket18 : checkedAt 6 29192000000 29433000000 275 2802007219 1322536201 0 = true := by decide +kernel
theorem ticket21 : checkedAt 6 29846000000 30024000000 350 2815222045 1310334784 0 = true := by decide +kernel
theorem ticket24 : checkedAt 6 30342000000 30483000000 450 2825457067 1300474579 0 = true := by decide +kernel
theorem ticket27 : checkedAt 6 30735000000 30848000000 550 2834007904 1292705779 0 = true := by decide +kernel
theorem ticket30 : checkedAt 6 31058000000 31155000000 700 2841102916 1286030446 0 = true := by decide +kernel
theorem ticket33 : checkedAt 6 31296000000 31300000000 450 2844615448 1280390767 0 = true := by decide +kernel

end Zolotarev.Nine
