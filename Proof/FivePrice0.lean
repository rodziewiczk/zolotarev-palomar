module

public import Proof.SevenPriceGrid

@[expose] public section

/-! Scale intervals for the Fourier comparison at five summands. -/

namespace Zolotarev.Five
open Seven.Tariff

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem ticket1 : checkedAt 2 20201000000 20354000000 325 2294904980 966686182 811313576 = true := by decide +kernel
theorem ticket3 : checkedAt 2 20400000000 20773000000 125 2467067149 1087054061 934010682 = true := by decide +kernel
theorem ticket4 : checkedAt 2 20773000000 21093000000 175 2470207595 1084386005 931490372 = true := by decide +kernel
theorem ticket9 : checkedAt 2 21560000000 22050000000 125 2662148178 1209912218 0 = true := by decide +kernel
theorem ticket18 : checkedAt 2 23825000000 24114000000 175 2791450834 1237577001 0 = true := by decide +kernel
theorem ticket19 : checkedAt 2 24114000000 24415000000 200 2807471532 1237085173 0 = true := by decide +kernel
theorem ticket23 : checkedAt 2 25218000000 25471000000 225 2857069405 1226178832 0 = true := by decide +kernel
theorem ticket32 : checkedAt 2 27461000000 27737000000 225 2943954519 1179316471 0 = true := by decide +kernel
theorem ticket41 : checkedAt 2 31231000000 31300000000 50 3059761398 1086179332 0 = true := by decide +kernel

end Zolotarev.Five
