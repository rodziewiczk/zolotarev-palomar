module

public import Proof.SevenGrid

@[expose] public section

namespace Zolotarev.Fifteen.Tail
open Seven.Grid

set_option maxHeartbeats 0
set_option maxRecDepth 8192

def test := checkAt 15 387299 40780

theorem row0 : test 21300000000 21650000000 336 = true := by decide +kernel
theorem row1 : test 21650000000 22018000000 312 = true := by decide +kernel
theorem row2 : test 22018000000 22402000000 288 = true := by decide +kernel
theorem row3 : test 22402000000 22832000000 288 = true := by decide +kernel
theorem row4 : test 22832000000 23280000000 264 = true := by decide +kernel
theorem row5 : test 23280000000 23741000000 240 = true := by decide +kernel
theorem row6 : test 23741000000 24258000000 240 = true := by decide +kernel
theorem row7 : test 24258000000 24789000000 216 = true := by decide +kernel
theorem row8 : test 24789000000 25387000000 216 = true := by decide +kernel
theorem row9 : test 25387000000 25998000000 192 = true := by decide +kernel
theorem row10 : test 25998000000 26692000000 192 = true := by decide +kernel
theorem row11 : test 26692000000 27398000000 168 = true := by decide +kernel
theorem row12 : test 27398000000 28209000000 168 = true := by decide +kernel
theorem row13 : test 28209000000 29029000000 144 = true := by decide +kernel
theorem row14 : test 29029000000 29985000000 144 = true := by decide +kernel
theorem row15 : test 29985000000 31113000000 144 = true := by decide +kernel
theorem row16 : test 31113000000 32287000000 120 = true := by decide +kernel
theorem row17 : test 32287000000 33712000000 120 = true := by decide +kernel
theorem row18 : test 33712000000 35201000000 96 = true := by decide +kernel
theorem row19 : test 35201000000 37083000000 96 = true := by decide +kernel
theorem row20 : test 37083000000 39042000000 72 = true := by decide +kernel
theorem row21 : test 39042000000 41660000000 72 = true := by decide +kernel
theorem row22 : test 41660000000 45297000000 72 = true := by decide +kernel
theorem row23 : test 45297000000 49504000000 48 = true := by decide +kernel
theorem row24 : test 49504000000 55880000000 48 = true := by decide +kernel
theorem row25 : test 55880000000 65846000000 48 = true := by decide +kernel
theorem row26 : test 65846000000 81133000000 48 = true := by decide +kernel
theorem row27 : test 81133000000 95000000000 48 = true := by decide +kernel

end Zolotarev.Fifteen.Tail
