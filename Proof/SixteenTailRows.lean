module

public import Proof.SevenGrid

@[expose] public section

namespace Zolotarev.Sixteen.Tail
open Seven.Grid

set_option maxHeartbeats 0
set_option maxRecDepth 8192

def test := checkAt 16 400000 40725

theorem row0 : test 21300000000 21653000000 312 = true := by decide +kernel
theorem row1 : test 21653000000 22048000000 312 = true := by decide +kernel
theorem row2 : test 22048000000 22460000000 288 = true := by decide +kernel
theorem row3 : test 22460000000 22886000000 264 = true := by decide +kernel
theorem row4 : test 22886000000 23361000000 264 = true := by decide +kernel
theorem row5 : test 23361000000 23850000000 240 = true := by decide +kernel
theorem row6 : test 23850000000 24397000000 240 = true := by decide +kernel
theorem row7 : test 24397000000 24957000000 216 = true := by decide +kernel
theorem row8 : test 24957000000 25585000000 216 = true := by decide +kernel
theorem row9 : test 25585000000 26225000000 192 = true := by decide +kernel
theorem row10 : test 26225000000 26947000000 192 = true := by decide +kernel
theorem row11 : test 26947000000 27678000000 168 = true := by decide +kernel
theorem row12 : test 27678000000 28511000000 168 = true := by decide +kernel
theorem row13 : test 28511000000 29346000000 144 = true := by decide +kernel
theorem row14 : test 29346000000 30311000000 144 = true := by decide +kernel
theorem row15 : test 30311000000 31438000000 144 = true := by decide +kernel
theorem row16 : test 31438000000 32594000000 120 = true := by decide +kernel
theorem row17 : test 32594000000 33980000000 120 = true := by decide +kernel
theorem row18 : test 33980000000 35393000000 96 = true := by decide +kernel
theorem row19 : test 35393000000 37150000000 96 = true := by decide +kernel
theorem row20 : test 37150000000 39393000000 96 = true := by decide +kernel
theorem row21 : test 39393000000 41839000000 72 = true := by decide +kernel
theorem row22 : test 41839000000 45174000000 72 = true := by decide +kernel
theorem row23 : test 45174000000 48823000000 48 = true := by decide +kernel
theorem row24 : test 48823000000 54234000000 48 = true := by decide +kernel
theorem row25 : test 54234000000 62590000000 48 = true := by decide +kernel
theorem row26 : test 62590000000 75650000000 48 = true := by decide +kernel
theorem row27 : test 75650000000 94787000000 48 = true := by decide +kernel
theorem row28 : test 94787000000 99000000000 48 = true := by decide +kernel

end Zolotarev.Sixteen.Tail
