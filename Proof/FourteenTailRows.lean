module

public import Proof.SevenGrid

@[expose] public section

namespace Zolotarev.Fourteen.Tail
open Seven.Grid

set_option maxHeartbeats 0
set_option maxRecDepth 8192

def test := checkAt 14 374166 40609

theorem row0 : test 21300000000 21579000000 384 = true := by decide +kernel
theorem row1 : test 21579000000 21891000000 384 = true := by decide +kernel
theorem row2 : test 21891000000 22202000000 336 = true := by decide +kernel
theorem row3 : test 22202000000 22551000000 336 = true := by decide +kernel
theorem row4 : test 22551000000 22918000000 312 = true := by decide +kernel
theorem row5 : test 22918000000 23302000000 288 = true := by decide +kernel
theorem row6 : test 23302000000 23700000000 264 = true := by decide +kernel
theorem row7 : test 23700000000 24147000000 264 = true := by decide +kernel
theorem row8 : test 24147000000 24611000000 240 = true := by decide +kernel
theorem row9 : test 24611000000 25135000000 240 = true := by decide +kernel
theorem row10 : test 25135000000 25679000000 216 = true := by decide +kernel
theorem row11 : test 25679000000 26299000000 216 = true := by decide +kernel
theorem row12 : test 26299000000 26944000000 192 = true := by decide +kernel
theorem row13 : test 26944000000 27687000000 192 = true := by decide +kernel
theorem row14 : test 27687000000 28463000000 168 = true := by decide +kernel
theorem row15 : test 28463000000 29371000000 168 = true := by decide +kernel
theorem row16 : test 29371000000 30327000000 144 = true := by decide +kernel
theorem row17 : test 30327000000 31472000000 144 = true := by decide +kernel
theorem row18 : test 31472000000 32691000000 120 = true := by decide +kernel
theorem row19 : test 32691000000 34200000000 120 = true := by decide +kernel
theorem row20 : test 34200000000 35835000000 96 = true := by decide +kernel
theorem row21 : test 35835000000 37955000000 96 = true := by decide +kernel
theorem row22 : test 37955000000 40307000000 72 = true := by decide +kernel
theorem row23 : test 40307000000 43563000000 72 = true := by decide +kernel
theorem row24 : test 43563000000 47225000000 48 = true := by decide +kernel
theorem row25 : test 47225000000 52720000000 48 = true := by decide +kernel
theorem row26 : test 52720000000 61239000000 48 = true := by decide +kernel
theorem row27 : test 61239000000 74374000000 48 = true := by decide +kernel
theorem row28 : test 74374000000 92942000000 48 = true := by decide +kernel
theorem row29 : test 92942000000 93000000000 48 = true := by decide +kernel

end Zolotarev.Fourteen.Tail
