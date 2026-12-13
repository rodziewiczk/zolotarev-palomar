module

public import Proof.SevenPriceGrid

@[expose] public section

namespace Zolotarev.Four
open Seven.Tariff

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem ticket0 : checkedAt 1 20000000000 20451000000 125 2578331099 1098747661 955035973 = true := by decide +kernel
theorem ticket4 : checkedAt 1 21230000000 21384000000 250 2590601803 1089859767 957768543 = true := by decide +kernel
theorem ticket8 : checkedAt 1 21727000000 21808000000 550 2598193621 1084121459 0 = true := by decide +kernel
theorem ticket14 : checkedAt 1 22552000000 22675000000 375 2704665089 1131106687 0 = true := by decide +kernel
theorem ticket18 : checkedAt 1 22860000000 23020000000 300 2748778095 1148928517 0 = true := by decide +kernel
theorem ticket23 : checkedAt 1 23480000000 23708000000 250 2817877071 1168115331 0 = true := by decide +kernel
theorem ticket27 : checkedAt 1 24070000000 24249000000 275 2833367089 1153601835 0 = true := by decide +kernel
theorem ticket31 : checkedAt 1 24753000000 24820000000 200 2850461991 1137147385 0 = true := by decide +kernel
theorem ticket35 : checkedAt 1 25297000000 25455000000 325 2869893805 1119735319 0 = true := by decide +kernel
theorem ticket39 : checkedAt 1 25840000000 26018000000 325 2887261975 1103603889 0 = true := by decide +kernel
theorem ticket43 : checkedAt 1 26615000000 26839000000 275 2912510183 1080072941 0 = true := by decide +kernel
theorem ticket47 : checkedAt 1 27404000000 27723000000 225 2939178067 1055319291 0 = true := by decide +kernel
theorem ticket51 : checkedAt 1 28650000000 29211000000 150 2983258989 1016348927 0 = true := by decide +kernel

end Zolotarev.Four
