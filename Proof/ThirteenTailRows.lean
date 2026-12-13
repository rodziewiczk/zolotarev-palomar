module

public import Proof.SevenGrid

@[expose] public section

namespace Zolotarev.Thirteen.Tail
open Seven.Grid

set_option maxHeartbeats 0
set_option maxRecDepth 8192

def test := checkAt 13 360556 40742

theorem row0 : test 21300000000 21580000000 384 = true := by decide +kernel
theorem row1 : test 21580000000 21896000000 384 = true := by decide +kernel
theorem row2 : test 21896000000 22214000000 336 = true := by decide +kernel
theorem row3 : test 22214000000 22549000000 312 = true := by decide +kernel
theorem row4 : test 22549000000 22927000000 312 = true := by decide +kernel
theorem row5 : test 22927000000 23327000000 288 = true := by decide +kernel
theorem row6 : test 23327000000 23747000000 264 = true := by decide +kernel
theorem row7 : test 23747000000 24184000000 240 = true := by decide +kernel
theorem row8 : test 24184000000 24681000000 240 = true := by decide +kernel
theorem row9 : test 24681000000 25200000000 216 = true := by decide +kernel
theorem row10 : test 25200000000 25796000000 216 = true := by decide +kernel
theorem row11 : test 25796000000 26420000000 192 = true := by decide +kernel
theorem row12 : test 26420000000 27146000000 192 = true := by decide +kernel
theorem row13 : test 27146000000 27912000000 168 = true := by decide +kernel
theorem row14 : test 27912000000 28703000000 144 = true := by decide +kernel
theorem row15 : test 28703000000 29647000000 144 = true := by decide +kernel
theorem row16 : test 29647000000 30623000000 120 = true := by decide +kernel
theorem row17 : test 30623000000 31819000000 120 = true := by decide +kernel
theorem row18 : test 31819000000 33313000000 120 = true := by decide +kernel
theorem row19 : test 33313000000 34955000000 96 = true := by decide +kernel
theorem row20 : test 34955000000 37108000000 96 = true := by decide +kernel
theorem row21 : test 37108000000 39553000000 72 = true := by decide +kernel
theorem row22 : test 39553000000 42987000000 72 = true := by decide +kernel
theorem row23 : test 42987000000 47013000000 48 = true := by decide +kernel
theorem row24 : test 47013000000 53147000000 48 = true := by decide +kernel
theorem row25 : test 53147000000 62715000000 48 = true := by decide +kernel
theorem row26 : test 62715000000 77199000000 48 = true := by decide +kernel
theorem row27 : test 77199000000 89000000000 48 = true := by decide +kernel

end Zolotarev.Thirteen.Tail
