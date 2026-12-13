module

public import Proof.SevenGrid

@[expose] public section

namespace Zolotarev.Eighteen.Tail
open Seven.Grid

set_option maxHeartbeats 0
set_option maxRecDepth 8192

def test := checkAt 18 424265 40798

theorem row0 : test 21300000000 21742000000 288 = true := by decide +kernel
theorem row1 : test 21742000000 22201000000 264 = true := by decide +kernel
theorem row2 : test 22201000000 22670000000 240 = true := by decide +kernel
theorem row3 : test 22670000000 23193000000 240 = true := by decide +kernel
theorem row4 : test 23193000000 23723000000 216 = true := by decide +kernel
theorem row5 : test 23723000000 24313000000 216 = true := by decide +kernel
theorem row6 : test 24313000000 24903000000 192 = true := by decide +kernel
theorem row7 : test 24903000000 25559000000 192 = true := by decide +kernel
theorem row8 : test 25559000000 26291000000 192 = true := by decide +kernel
theorem row9 : test 26291000000 27021000000 168 = true := by decide +kernel
theorem row10 : test 27021000000 27839000000 168 = true := by decide +kernel
theorem row11 : test 27839000000 28760000000 168 = true := by decide +kernel
theorem row12 : test 28760000000 29680000000 144 = true := by decide +kernel
theorem row13 : test 29680000000 30729000000 144 = true := by decide +kernel
theorem row14 : test 30729000000 31937000000 144 = true := by decide +kernel
theorem row15 : test 31937000000 33160000000 120 = true := by decide +kernel
theorem row16 : test 33160000000 34602000000 120 = true := by decide +kernel
theorem row17 : test 34602000000 36042000000 96 = true := by decide +kernel
theorem row18 : test 36042000000 37797000000 96 = true := by decide +kernel
theorem row19 : test 37797000000 39988000000 96 = true := by decide +kernel
theorem row20 : test 39988000000 42278000000 72 = true := by decide +kernel
theorem row21 : test 42278000000 45314000000 72 = true := by decide +kernel
theorem row22 : test 45314000000 49510000000 72 = true := by decide +kernel
theorem row23 : test 49510000000 54420000000 48 = true := by decide +kernel
theorem row24 : test 54420000000 61881000000 48 = true := by decide +kernel
theorem row25 : test 61881000000 73596000000 48 = true := by decide +kernel
theorem row26 : test 73596000000 91542000000 48 = true := by decide +kernel
theorem row27 : test 91542000000 104000000000 48 = true := by decide +kernel

end Zolotarev.Eighteen.Tail
