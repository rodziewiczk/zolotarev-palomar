module

public import Proof.SevenPriceGrid

@[expose] public section

namespace Zolotarev.Four
open Seven.Tariff

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem ticket2 : checkedAt 1 20779000000 21023000000 175 2585269621 1093920467 957604921 = true := by decide +kernel
theorem ticket6 : checkedAt 1 21523000000 21634000000 375 2594920207 1086608147 957165887 = true := by decide +kernel
theorem ticket11 : checkedAt 1 22065000000 22249000000 250 2694216119 1138975409 0 = true := by decide +kernel
theorem ticket13 : checkedAt 1 22415000000 22552000000 325 2701555013 1133479077 0 = true := by decide +kernel
theorem ticket17 : checkedAt 1 22851000000 22860000000 275 2711030049 1126201719 0 = true := by decide +kernel
theorem ticket20 : checkedAt 1 23100000000 23303000000 250 2786387113 1163773871 0 = true := by decide +kernel
theorem ticket25 : checkedAt 1 23907000000 24063000000 225 2827945727 1158473263 0 = true := by decide +kernel
theorem ticket30 : checkedAt 1 24595000000 24753000000 300 2848485017 1139682467 0 = true := by decide +kernel
theorem ticket34 : checkedAt 1 25140000000 25297000000 325 2865000059 1124236689 0 = true := by decide +kernel
theorem ticket38 : checkedAt 1 25794000000 25840000000 200 2880301943 1104788769 0 = true := by decide +kernel
theorem ticket40 : checkedAt 1 26018000000 26208000000 325 2893018677 1098108765 0 = true := by decide +kernel
theorem ticket44 : checkedAt 1 26839000000 27076000000 250 2919811121 1073330039 0 = true := by decide +kernel
theorem ticket49 : checkedAt 1 28085000000 28505000000 175 2962126423 1033981739 0 = true := by decide +kernel
theorem ticket53 : checkedAt 1 29915000000 30833000000 100 3026011939 976225493 0 = true := by decide +kernel

end Zolotarev.Four
