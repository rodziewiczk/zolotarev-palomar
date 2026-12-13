module

public import Proof.SevenGrid

@[expose] public section

namespace Zolotarev.Seventeen.Tail
open Seven.Grid

set_option maxHeartbeats 0
set_option maxRecDepth 8192

def test := checkAt 17 412311 40781

theorem row0 : test 21300000000 21691000000 288 = true := by decide +kernel
theorem row1 : test 21691000000 22128000000 288 = true := by decide +kernel
theorem row2 : test 22128000000 22581000000 264 = true := by decide +kernel
theorem row3 : test 22581000000 23044000000 240 = true := by decide +kernel
theorem row4 : test 23044000000 23560000000 240 = true := by decide +kernel
theorem row5 : test 23560000000 24084000000 216 = true := by decide +kernel
theorem row6 : test 24084000000 24668000000 216 = true := by decide +kernel
theorem row7 : test 24668000000 25254000000 192 = true := by decide +kernel
theorem row8 : test 25254000000 25909000000 192 = true := by decide +kernel
theorem row9 : test 25909000000 26643000000 192 = true := by decide +kernel
theorem row10 : test 26643000000 27381000000 168 = true := by decide +kernel
theorem row11 : test 27381000000 28214000000 168 = true := by decide +kernel
theorem row12 : test 28214000000 29161000000 168 = true := by decide +kernel
theorem row13 : test 29161000000 30122000000 144 = true := by decide +kernel
theorem row14 : test 30122000000 31232000000 144 = true := by decide +kernel
theorem row15 : test 31232000000 32349000000 120 = true := by decide +kernel
theorem row16 : test 32349000000 33668000000 120 = true := by decide +kernel
theorem row17 : test 33668000000 35252000000 120 = true := by decide +kernel
theorem row18 : test 35252000000 36904000000 96 = true := by decide +kernel
theorem row19 : test 36904000000 38972000000 96 = true := by decide +kernel
theorem row20 : test 38972000000 41122000000 72 = true := by decide +kernel
theorem row21 : test 41122000000 43975000000 72 = true := by decide +kernel
theorem row22 : test 43975000000 47915000000 72 = true := by decide +kernel
theorem row23 : test 47915000000 52473000000 48 = true := by decide +kernel
theorem row24 : test 52473000000 59373000000 48 = true := by decide +kernel
theorem row25 : test 59373000000 70178000000 48 = true := by decide +kernel
theorem row26 : test 70178000000 86806000000 48 = true := by decide +kernel
theorem row27 : test 86806000000 102000000000 48 = true := by decide +kernel

end Zolotarev.Seventeen.Tail
