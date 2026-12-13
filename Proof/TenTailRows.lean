module

public import Proof.SevenGrid

@[expose] public section

namespace Zolotarev.Ten.Tail
open Seven.Grid

set_option maxHeartbeats 0
set_option maxRecDepth 8192

def test := checkAt 10 316228 40650

theorem row0 : test 21300000000 21497000000 528 = true := by decide +kernel
theorem row1 : test 21497000000 21705000000 480 = true := by decide +kernel
theorem row2 : test 21705000000 21922000000 432 = true := by decide +kernel
theorem row3 : test 21922000000 22172000000 432 = true := by decide +kernel
theorem row4 : test 22172000000 22433000000 384 = true := by decide +kernel
theorem row5 : test 22433000000 22735000000 384 = true := by decide +kernel
theorem row6 : test 22735000000 23050000000 336 = true := by decide +kernel
theorem row7 : test 23050000000 23395000000 312 = true := by decide +kernel
theorem row8 : test 23395000000 23772000000 288 = true := by decide +kernel
theorem row9 : test 23772000000 24184000000 264 = true := by decide +kernel
theorem row10 : test 24184000000 24632000000 240 = true := by decide +kernel
theorem row11 : test 24632000000 25118000000 216 = true := by decide +kernel
theorem row12 : test 25118000000 25700000000 216 = true := by decide +kernel
theorem row13 : test 25700000000 26342000000 192 = true := by decide +kernel
theorem row14 : test 26342000000 27046000000 168 = true := by decide +kernel
theorem row15 : test 27046000000 27807000000 144 = true := by decide +kernel
theorem row16 : test 27807000000 28758000000 144 = true := by decide +kernel
theorem row17 : test 28758000000 29810000000 120 = true := by decide +kernel
theorem row18 : test 29810000000 31171000000 120 = true := by decide +kernel
theorem row19 : test 31171000000 32729000000 96 = true := by decide +kernel
theorem row20 : test 32729000000 34429000000 72 = true := by decide +kernel
theorem row21 : test 34429000000 36803000000 72 = true := by decide +kernel
theorem row22 : test 36803000000 39357000000 48 = true := by decide +kernel
theorem row23 : test 39357000000 43165000000 48 = true := by decide +kernel
theorem row24 : test 43165000000 49008000000 48 = true := by decide +kernel
theorem row25 : test 49008000000 58026000000 48 = true := by decide +kernel
theorem row26 : test 58026000000 71210000000 48 = true := by decide +kernel
theorem row27 : test 71210000000 78000000000 48 = true := by decide +kernel

end Zolotarev.Ten.Tail
