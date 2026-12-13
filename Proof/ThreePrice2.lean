module

public import Proof.SevenPriceGrid

@[expose] public section

namespace Zolotarev.Three
open Seven.Tariff

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem ticket1 : checkedAt 0 20340000000 20604000000 175 2699406370 1066761303 954510313 = true := by decide +kernel
theorem ticket5 : checkedAt 0 21150000000 21294000000 325 2708600807 1060027882 959894284 = true := by decide +kernel
theorem ticket9 : checkedAt 0 21615000000 21704000000 500 2717287148 1053340256 0 = true := by decide +kernel
theorem ticket12 : checkedAt 0 21849000000 21850000000 325 2720829514 1050527752 0 = true := by decide +kernel
theorem ticket16 : checkedAt 0 22120000000 22378000000 200 2829225324 1101675728 0 = true := by decide +kernel
theorem ticket19 : checkedAt 0 22847000000 23072000000 200 2849262690 1082889309 0 = true := by decide +kernel
theorem ticket23 : checkedAt 0 23557000000 23810000000 200 2872446646 1061325331 0 = true := by decide +kernel
theorem ticket28 : checkedAt 0 25094000000 25549000000 150 2928264268 1008885175 0 = true := by decide +kernel
theorem ticket32 : checkedAt 0 27690000000 29115000000 75 3029945017 913307604 0 = true := by decide +kernel

end Zolotarev.Three
