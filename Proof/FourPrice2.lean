module

public import Proof.SevenPriceGrid

@[expose] public section

namespace Zolotarev.Four
open Seven.Tariff

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem ticket1 : checkedAt 1 20451000000 20779000000 150 2582148565 1096210883 956633967 = true := by decide +kernel
theorem ticket5 : checkedAt 1 21384000000 21523000000 325 2592714573 1087930433 956941643 = true := by decide +kernel
theorem ticket9 : checkedAt 1 21808000000 21840000000 450 2598193621 1082077451 0 = true := by decide +kernel
theorem ticket15 : checkedAt 1 22675000000 22760000000 350 2706295525 1128992153 0 = true := by decide +kernel
theorem ticket19 : checkedAt 1 23020000000 23100000000 225 2751015607 1147057157 0 = true := by decide +kernel
theorem ticket22 : checkedAt 1 23474000000 23480000000 150 2791278943 1156248043 0 = true := by decide +kernel
theorem ticket24 : checkedAt 1 23708000000 23907000000 250 2823414815 1162772749 0 = true := by decide +kernel
theorem ticket29 : checkedAt 1 24428000000 24595000000 300 2843701079 1144113013 0 = true := by decide +kernel
theorem ticket33 : checkedAt 1 24982000000 25140000000 325 2860120085 1128678387 0 = true := by decide +kernel
theorem ticket37 : checkedAt 1 25616000000 25794000000 350 2880301943 1110081353 0 = true := by decide +kernel
theorem ticket42 : checkedAt 1 26401000000 26615000000 300 2905658553 1086526109 0 = true := by decide +kernel
theorem ticket46 : checkedAt 1 27140000000 27404000000 225 2929708349 1064033455 0 = true := by decide +kernel
theorem ticket50 : checkedAt 1 28505000000 28650000000 100 2962126423 1017378419 0 = true := by decide +kernel
theorem ticket54 : checkedAt 1 30833000000 31300000000 50 3026011939 947012897 0 = true := by decide +kernel

end Zolotarev.Four
