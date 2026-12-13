module

public import Proof.SevenPriceGrid

@[expose] public section

namespace Zolotarev.Six
open Seven.Tariff

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem ticket3 : checkedAt 3 20933000000 21121000000 250 2320232281 1016173760 859550522 = true := by decide +kernel
theorem ticket8 : checkedAt 3 21560000000 22157000000 75 2653058944 1262806450 0 = true := by decide +kernel
theorem ticket9 : checkedAt 3 22157000000 22300000000 75 2653058944 1196676370 0 = true := by decide +kernel
theorem ticket11 : checkedAt 3 22806000000 23247000000 125 2667489929 1248993483 0 = true := by decide +kernel
theorem ticket13 : checkedAt 3 23619000000 23931000000 175 2679504918 1237921032 0 = true := by decide +kernel
theorem ticket16 : checkedAt 3 24404000000 24778000000 150 2777823170 1285396033 0 = true := by decide +kernel
theorem ticket19 : checkedAt 3 25420000000 25694000000 225 2799174946 1265373814 0 = true := by decide +kernel
theorem ticket24 : checkedAt 3 26543000000 26706000000 325 2825075627 1241110391 0 = true := by decide +kernel
theorem ticket29 : checkedAt 3 27230000000 27459000000 275 2880630493 1248879927 0 = true := by decide +kernel
theorem ticket34 : checkedAt 3 28285000000 28482000000 325 2908825602 1222181623 0 = true := by decide +kernel
theorem ticket39 : checkedAt 3 29259000000 29455000000 325 2936025121 1196715447 0 = true := by decide +kernel
theorem ticket44 : checkedAt 3 30306000000 30552000000 300 2966221213 1168344839 0 = true := by decide +kernel

end Zolotarev.Six
