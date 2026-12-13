module

public import Proof.SevenGrid

@[expose] public section

namespace Zolotarev.Nine.Tail
open Seven.Grid

set_option maxHeartbeats 0
set_option maxRecDepth 8192

def test := checkAt 9 300000 40367

theorem row0 : test 21300000000 21418000000 768 = true := by decide +kernel
theorem row1 : test 21418000000 21547000000 720 = true := by decide +kernel
theorem row2 : test 21547000000 21687000000 672 = true := by decide +kernel
theorem row3 : test 21687000000 21839000000 624 = true := by decide +kernel
theorem row4 : test 21839000000 22003000000 576 = true := by decide +kernel
theorem row5 : test 22003000000 22179000000 528 = true := by decide +kernel
theorem row6 : test 22179000000 22367000000 480 = true := by decide +kernel
theorem row7 : test 22367000000 22587000000 480 = true := by decide +kernel
theorem row8 : test 22587000000 22822000000 432 = true := by decide +kernel
theorem row9 : test 22822000000 23071000000 384 = true := by decide +kernel
theorem row10 : test 23071000000 23365000000 384 = true := by decide +kernel
theorem row11 : test 23365000000 23677000000 336 = true := by decide +kernel
theorem row12 : test 23677000000 24026000000 312 = true := by decide +kernel
theorem row13 : test 24026000000 24418000000 288 = true := by decide +kernel
theorem row14 : test 24418000000 24858000000 264 = true := by decide +kernel
theorem row15 : test 24858000000 25354000000 240 = true := by decide +kernel
theorem row16 : test 25354000000 25913000000 216 = true := by decide +kernel
theorem row17 : test 25913000000 26543000000 192 = true := by decide +kernel
theorem row18 : test 26543000000 27251000000 168 = true := by decide +kernel
theorem row19 : test 27251000000 28039000000 144 = true := by decide +kernel
theorem row20 : test 28039000000 29048000000 144 = true := by decide +kernel
theorem row21 : test 29048000000 30212000000 120 = true := by decide +kernel
theorem row22 : test 30212000000 31528000000 96 = true := by decide +kernel
theorem row23 : test 31528000000 33320000000 96 = true := by decide +kernel
theorem row24 : test 33320000000 35425000000 72 = true := by decide +kernel
theorem row25 : test 35425000000 38465000000 72 = true := by decide +kernel
theorem row26 : test 38465000000 42162000000 48 = true := by decide +kernel
theorem row27 : test 42162000000 47814000000 48 = true := by decide +kernel
theorem row28 : test 47814000000 56419000000 48 = true := by decide +kernel
theorem row29 : test 56419000000 68722000000 48 = true := by decide +kernel
theorem row30 : test 68722000000 75000000000 48 = true := by decide +kernel

end Zolotarev.Nine.Tail
