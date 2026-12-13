module

public import Proof.SevenPriceGrid

@[expose] public section

namespace Zolotarev.Four
open Seven.Tariff

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem ticket3 : checkedAt 1 21023000000 21230000000 225 2588026641 1091562315 957046037 = true := by decide +kernel
theorem ticket7 : checkedAt 1 21634000000 21727000000 450 2596443157 1085159519 0 = true := by decide +kernel
theorem ticket10 : checkedAt 1 21840000000 22065000000 225 2690072269 1142097517 0 = true := by decide +kernel
theorem ticket12 : checkedAt 1 22249000000 22415000000 300 2698163733 1136023077 0 = true := by decide +kernel
theorem ticket16 : checkedAt 1 22760000000 22851000000 400 2711030049 1128833213 0 = true := by decide +kernel
theorem ticket21 : checkedAt 1 23303000000 23474000000 250 2791278943 1159709267 0 = true := by decide +kernel
theorem ticket26 : checkedAt 1 24063000000 24070000000 150 2827945727 1153404713 0 = true := by decide +kernel
theorem ticket28 : checkedAt 1 24249000000 24428000000 300 2838666445 1148744957 0 = true := by decide +kernel
theorem ticket32 : checkedAt 1 24820000000 24982000000 325 2855379045 1133240733 0 = true := by decide +kernel
theorem ticket36 : checkedAt 1 25455000000 25616000000 325 2874849939 1115115451 0 = true := by decide +kernel
theorem ticket41 : checkedAt 1 26208000000 26401000000 300 2899043501 1092552647 0 = true := by decide +kernel
theorem ticket45 : checkedAt 1 27076000000 27140000000 150 2919811121 1064580323 0 = true := by decide +kernel
theorem ticket48 : checkedAt 1 27723000000 28085000000 200 2949832611 1045312983 0 = true := by decide +kernel
theorem ticket52 : checkedAt 1 29211000000 29915000000 125 3002331117 998482517 0 = true := by decide +kernel

end Zolotarev.Four
