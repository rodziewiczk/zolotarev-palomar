module

public import Proof.SevenGrid

@[expose] public section

namespace Zolotarev.Eleven.Tail
open Seven.Grid

set_option maxHeartbeats 0
set_option maxRecDepth 8192

def test := checkAt 11 331663 40633

theorem row0 : test 21300000000 21505000000 480 = true := by decide +kernel
theorem row1 : test 21505000000 21739000000 480 = true := by decide +kernel
theorem row2 : test 21739000000 21983000000 432 = true := by decide +kernel
theorem row3 : test 21983000000 22232000000 384 = true := by decide +kernel
theorem row4 : test 22232000000 22517000000 384 = true := by decide +kernel
theorem row5 : test 22517000000 22806000000 336 = true := by decide +kernel
theorem row6 : test 22806000000 23138000000 336 = true := by decide +kernel
theorem row7 : test 23138000000 23497000000 312 = true := by decide +kernel
theorem row8 : test 23497000000 23885000000 288 = true := by decide +kernel
theorem row9 : test 23885000000 24302000000 264 = true := by decide +kernel
theorem row10 : test 24302000000 24748000000 240 = true := by decide +kernel
theorem row11 : test 24748000000 25222000000 216 = true := by decide +kernel
theorem row12 : test 25222000000 25780000000 216 = true := by decide +kernel
theorem row13 : test 25780000000 26380000000 192 = true := by decide +kernel
theorem row14 : test 26380000000 27016000000 168 = true := by decide +kernel
theorem row15 : test 27016000000 27783000000 168 = true := by decide +kernel
theorem row16 : test 27783000000 28609000000 144 = true := by decide +kernel
theorem row17 : test 28609000000 29629000000 144 = true := by decide +kernel
theorem row18 : test 29629000000 30750000000 120 = true := by decide +kernel
theorem row19 : test 30750000000 32185000000 120 = true := by decide +kernel
theorem row20 : test 32185000000 33814000000 96 = true := by decide +kernel
theorem row21 : test 33814000000 35573000000 72 = true := by decide +kernel
theorem row22 : test 35573000000 38007000000 72 = true := by decide +kernel
theorem row23 : test 38007000000 41498000000 72 = true := by decide +kernel
theorem row24 : test 41498000000 45776000000 48 = true := by decide +kernel
theorem row25 : test 45776000000 52362000000 48 = true := by decide +kernel
theorem row26 : test 52362000000 62524000000 48 = true := by decide +kernel
theorem row27 : test 62524000000 77221000000 48 = true := by decide +kernel
theorem row28 : test 77221000000 82000000000 48 = true := by decide +kernel

end Zolotarev.Eleven.Tail
