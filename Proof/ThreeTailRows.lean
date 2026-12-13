module

public import Proof.SevenGrid

@[expose] public section

namespace Zolotarev.Three.Tail
open Seven.Grid

set_option maxHeartbeats 0
set_option maxRecDepth 8192

def test := checkAt 3 173206 39815

theorem row0 : test 21300000000 21805000000 144 = true := by decide +kernel
theorem row1 : test 21805000000 22424000000 120 = true := by decide +kernel
theorem row2 : test 22424000000 23165000000 96 = true := by decide +kernel
theorem row3 : test 23165000000 24225000000 96 = true := by decide +kernel
theorem row4 : test 24225000000 25523000000 72 = true := by decide +kernel
theorem row5 : test 25523000000 26948000000 48 = true := by decide +kernel
theorem row6 : test 26948000000 28998000000 48 = true := by decide +kernel
theorem row7 : test 28998000000 31888000000 48 = true := by decide +kernel
theorem row8 : test 31888000000 35792000000 48 = true := by decide +kernel
theorem row9 : test 35792000000 40709000000 48 = true := by decide +kernel
theorem row10 : test 40709000000 44000000000 48 = true := by decide +kernel

end Zolotarev.Three.Tail
