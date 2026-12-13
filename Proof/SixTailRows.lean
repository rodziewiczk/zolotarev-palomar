module

public import Proof.SevenGrid

@[expose] public section

namespace Zolotarev.Six.Tail
open Seven.Grid

set_option maxHeartbeats 0
set_option maxRecDepth 8192

def test := checkAt 6 244949 40374

theorem row0 : test 21300000000 21478000000 528 = true := by decide +kernel
theorem row1 : test 21478000000 21664000000 432 = true := by decide +kernel
theorem row2 : test 21664000000 21896000000 432 = true := by decide +kernel
theorem row3 : test 21896000000 22162000000 384 = true := by decide +kernel
theorem row4 : test 22162000000 22446000000 312 = true := by decide +kernel
theorem row5 : test 22446000000 22784000000 288 = true := by decide +kernel
theorem row6 : test 22784000000 23155000000 240 = true := by decide +kernel
theorem row7 : test 23155000000 23592000000 216 = true := by decide +kernel
theorem row8 : test 23592000000 24109000000 192 = true := by decide +kernel
theorem row9 : test 24109000000 24722000000 168 = true := by decide +kernel
theorem row10 : test 24722000000 25448000000 144 = true := by decide +kernel
theorem row11 : test 25448000000 26301000000 120 = true := by decide +kernel
theorem row12 : test 26301000000 27279000000 96 = true := by decide +kernel
theorem row13 : test 27279000000 28648000000 96 = true := by decide +kernel
theorem row14 : test 28648000000 30273000000 72 = true := by decide +kernel
theorem row15 : test 30273000000 32653000000 72 = true := by decide +kernel
theorem row16 : test 32653000000 35540000000 48 = true := by decide +kernel
theorem row17 : test 35540000000 39916000000 48 = true := by decide +kernel
theorem row18 : test 39916000000 46445000000 48 = true := by decide +kernel
theorem row19 : test 46445000000 55571000000 48 = true := by decide +kernel
theorem row20 : test 55571000000 61000000000 48 = true := by decide +kernel

end Zolotarev.Six.Tail
