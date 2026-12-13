module

public import Proof.SevenGrid

@[expose] public section

/-!
Each inequality is checked by reduction of natural numbers in the kernel.
The left and right arguments are scaled third moments. The last argument
is the number of uniform subintervals in that row.
-/

namespace Zolotarev.Seven.Grid

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem row0 : check 21300000000 21370000000 1152 = true := by decide +kernel
theorem row1 : check 21370000000 21450000000 1056 = true := by decide +kernel
theorem row2 : check 21450000000 21540000000 984 = true := by decide +kernel
theorem row3 : check 21540000000 21640000000 888 = true := by decide +kernel
theorem row4 : check 21640000000 21750000000 816 = true := by decide +kernel
theorem row5 : check 21750000000 21870000000 744 = true := by decide +kernel
theorem row6 : check 21870000000 22000000000 672 = true := by decide +kernel
theorem row7 : check 22000000000 22150000000 624 = true := by decide +kernel
theorem row8 : check 22150000000 22320000000 576 = true := by decide +kernel
theorem row9 : check 22320000000 22510000000 528 = true := by decide +kernel
theorem row10 : check 22510000000 22730000000 480 = true := by decide +kernel
theorem row11 : check 22730000000 22980000000 432 = true := by decide +kernel
theorem row12 : check 22980000000 23260000000 384 = true := by decide +kernel
theorem row13 : check 23260000000 23590000000 360 = true := by decide +kernel
theorem row14 : check 23590000000 23960000000 312 = true := by decide +kernel
theorem row15 : check 23960000000 24400000000 288 = true := by decide +kernel
theorem row16 : check 24400000000 24930000000 264 = true := by decide +kernel
theorem row17 : check 24930000000 25530000000 216 = true := by decide +kernel
theorem row18 : check 25530000000 26250000000 192 = true := by decide +kernel
theorem row19 : check 26250000000 27120000000 168 = true := by decide +kernel
theorem row20 : check 27120000000 28290000000 168 = true := by decide +kernel
theorem row21 : check 28290000000 29780000000 144 = true := by decide +kernel
theorem row22 : check 29780000000 31730000000 120 = true := by decide +kernel
theorem row23 : check 31730000000 34320000000 96 = true := by decide +kernel
theorem row24 : check 34320000000 38150000000 96 = true := by decide +kernel
theorem row25 : check 38150000000 43560000000 72 = true := by decide +kernel
theorem row26 : check 43560000000 51560000000 72 = true := by decide +kernel
theorem row27 : check 51560000000 62530000000 72 = true := by decide +kernel
theorem row28 : check 62530000000 66000000000 72 = true := by decide +kernel

end Zolotarev.Seven.Grid
