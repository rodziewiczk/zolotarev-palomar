module

public import Proof.SevenPriceGrid

@[expose] public section

namespace Zolotarev.Three
open Seven.Tariff

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem ticket0 : checkedAt 0 20000000000 20340000000 150 2698881108 1067096363 949560065 = true := by decide +kernel
theorem ticket4 : checkedAt 0 20990000000 21150000000 275 2705754128 1061846484 959365376 = true := by decide +kernel
theorem ticket8 : checkedAt 0 21516000000 21615000000 450 2715218695 1054922846 960454667 = true := by decide +kernel
theorem ticket13 : checkedAt 0 21850000000 21983000000 350 2755939405 1069058345 0 = true := by decide +kernel
theorem ticket18 : checkedAt 0 22618000000 22847000000 200 2842524436 1089210117 0 = true := by decide +kernel
theorem ticket22 : checkedAt 0 23320000000 23557000000 200 2864435147 1068865954 0 = true := by decide +kernel
theorem ticket26 : checkedAt 0 24368000000 24696000000 175 2901006860 1034514855 0 = true := by decide +kernel
theorem ticket30 : checkedAt 0 26082000000 26719000000 100 2964748086 974611433 0 = true := by decide +kernel

end Zolotarev.Three
