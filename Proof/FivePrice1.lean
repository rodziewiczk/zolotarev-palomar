module

public import Proof.SevenPriceGrid

@[expose] public section

/-! Scale intervals for the Fourier comparison at five summands. -/

namespace Zolotarev.Five
open Seven.Tariff

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem ticket0 : checkedAt 2 20000000000 20201000000 250 2293180781 968138296 812809243 = true := by decide +kernel
theorem ticket5 : checkedAt 2 21093000000 21316000000 200 2471835050 1081206620 930502211 = true := by decide +kernel
theorem ticket12 : checkedAt 2 22300000000 22496000000 100 2678054776 1208300740 0 = true := by decide +kernel
theorem ticket14 : checkedAt 2 22530000000 22847000000 175 2683642034 1203068627 0 = true := by decide +kernel
theorem ticket20 : checkedAt 2 24415000000 24693000000 200 2821995702 1235714973 0 = true := by decide +kernel
theorem ticket25 : checkedAt 2 25713000000 25947000000 225 2876997735 1218113037 0 = true := by decide +kernel
theorem ticket27 : checkedAt 2 26199000000 26450000000 250 2896556103 1208237573 0 = true := by decide +kernel
theorem ticket36 : checkedAt 2 28686000000 29044000000 175 2988470258 1147573639 0 = true := by decide +kernel

end Zolotarev.Five
