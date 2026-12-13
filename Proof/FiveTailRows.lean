module

public import Proof.SevenGrid

@[expose] public section

/-! Uniform upper sums for five summands, scaled by 10^10.
The intervals meet at the same integer endpoint. -/

namespace Zolotarev.Five.Tail

open Seven.Grid

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def test := checkAt 5 223610 40098

theorem row0 : test 21300000000 21481000000 432 = true := by decide +kernel
theorem row1 : test 21481000000 21690000000 384 = true := by decide +kernel
theorem row2 : test 21690000000 21931000000 336 = true := by decide +kernel
theorem row3 : test 21931000000 22203000000 288 = true := by decide +kernel
theorem row4 : test 22203000000 22533000000 264 = true := by decide +kernel
theorem row5 : test 22533000000 22899000000 216 = true := by decide +kernel
theorem row6 : test 22899000000 23337000000 192 = true := by decide +kernel
theorem row7 : test 23337000000 23862000000 168 = true := by decide +kernel
theorem row8 : test 23862000000 24490000000 144 = true := by decide +kernel
theorem row9 : test 24490000000 25234000000 120 = true := by decide +kernel
theorem row10 : test 25234000000 26090000000 96 = true := by decide +kernel
theorem row11 : test 26090000000 27301000000 96 = true := by decide +kernel
theorem row12 : test 27301000000 28740000000 72 = true := by decide +kernel
theorem row13 : test 28740000000 30849000000 72 = true := by decide +kernel
theorem row14 : test 30849000000 33980000000 72 = true := by decide +kernel
theorem row15 : test 33980000000 38624000000 72 = true := by decide +kernel
theorem row16 : test 38624000000 45278000000 72 = true := by decide +kernel
theorem row17 : test 45278000000 54029000000 72 = true := by decide +kernel
theorem row18 : test 54029000000 56000000000 72 = true := by decide +kernel

end Zolotarev.Five.Tail
