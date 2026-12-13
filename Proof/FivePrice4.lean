module

public import Proof.SevenPriceGrid

@[expose] public section

/-! Scale intervals for the Fourier comparison at five summands. -/

namespace Zolotarev.Five
open Seven.Tariff

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem ticket10 : checkedAt 2 22050000000 22298000000 100 2667062194 1205706047 0 = true := by decide +kernel
theorem ticket11 : checkedAt 2 22298000000 22300000000 75 2667062194 1199360159 0 = true := by decide +kernel
theorem ticket17 : checkedAt 2 23513000000 23825000000 175 2773145608 1235593747 0 = true := by decide +kernel
theorem ticket22 : checkedAt 2 24950000000 25218000000 225 2845983675 1229843265 0 = true := by decide +kernel
theorem ticket24 : checkedAt 2 25471000000 25713000000 225 2867378217 1222279085 0 = true := by decide +kernel
theorem ticket26 : checkedAt 2 25947000000 26199000000 250 2886618458 1213195374 0 = true := by decide +kernel
theorem ticket33 : checkedAt 2 27737000000 28038000000 225 2954275479 1172094191 0 = true := by decide +kernel
theorem ticket35 : checkedAt 2 28341000000 28686000000 200 2976432849 1156428882 0 = true := by decide +kernel
theorem ticket39 : checkedAt 2 29938000000 30532000000 150 3034709546 1111693737 0 = true := by decide +kernel

end Zolotarev.Five
