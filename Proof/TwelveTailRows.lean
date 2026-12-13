module

public import Proof.SevenGrid

@[expose] public section

namespace Zolotarev.Twelve.Tail
open Seven.Grid

set_option maxHeartbeats 0
set_option maxRecDepth 8192

def test := checkAt 12 346411 40640

theorem row0 : test 21300000000 21527000000 432 = true := by decide +kernel
theorem row1 : test 21527000000 21783000000 432 = true := by decide +kernel
theorem row2 : test 21783000000 22044000000 384 = true := by decide +kernel
theorem row3 : test 22044000000 22339000000 384 = true := by decide +kernel
theorem row4 : test 22339000000 22636000000 336 = true := by decide +kernel
theorem row5 : test 22636000000 22973000000 336 = true := by decide +kernel
theorem row6 : test 22973000000 23333000000 312 = true := by decide +kernel
theorem row7 : test 23333000000 23716000000 288 = true := by decide +kernel
theorem row8 : test 23716000000 24122000000 264 = true := by decide +kernel
theorem row9 : test 24122000000 24588000000 264 = true := by decide +kernel
theorem row10 : test 24588000000 25085000000 240 = true := by decide +kernel
theorem row11 : test 25085000000 25612000000 216 = true := by decide +kernel
theorem row12 : test 25612000000 26226000000 216 = true := by decide +kernel
theorem row13 : test 26226000000 26883000000 192 = true := by decide +kernel
theorem row14 : test 26883000000 27578000000 168 = true := by decide +kernel
theorem row15 : test 27578000000 28407000000 168 = true := by decide +kernel
theorem row16 : test 28407000000 29295000000 144 = true := by decide +kernel
theorem row17 : test 29295000000 30381000000 144 = true := by decide +kernel
theorem row18 : test 30381000000 31567000000 120 = true := by decide +kernel
theorem row19 : test 31567000000 32814000000 96 = true := by decide +kernel
theorem row20 : test 32814000000 34425000000 96 = true := by decide +kernel
theorem row21 : test 34425000000 36563000000 96 = true := by decide +kernel
theorem row22 : test 36563000000 39037000000 72 = true := by decide +kernel
theorem row23 : test 39037000000 42554000000 72 = true := by decide +kernel
theorem row24 : test 42554000000 46794000000 48 = true := by decide +kernel
theorem row25 : test 46794000000 53300000000 48 = true := by decide +kernel
theorem row26 : test 53300000000 63396000000 48 = true := by decide +kernel
theorem row27 : test 63396000000 78273000000 48 = true := by decide +kernel
theorem row28 : test 78273000000 86000000000 48 = true := by decide +kernel

end Zolotarev.Twelve.Tail
