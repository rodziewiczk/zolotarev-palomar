module

public import Proof.SevenGrid

@[expose] public section

namespace Zolotarev.Four.Tail
open Seven.Grid

set_option maxHeartbeats 0
set_option maxRecDepth 8192

def test := checkAt 4 200000 39508

theorem row0 : test 21300000000 21472000000 432 = true := by decide +kernel
theorem row1 : test 21472000000 21679000000 384 = true := by decide +kernel
theorem row2 : test 21679000000 21927000000 336 = true := by decide +kernel
theorem row3 : test 21927000000 22223000000 288 = true := by decide +kernel
theorem row4 : test 22223000000 22570000000 240 = true := by decide +kernel
theorem row5 : test 22570000000 22963000000 192 = true := by decide +kernel
theorem row6 : test 22963000000 23445000000 168 = true := by decide +kernel
theorem row7 : test 23445000000 24036000000 144 = true := by decide +kernel
theorem row8 : test 24036000000 24754000000 120 = true := by decide +kernel
theorem row9 : test 24754000000 25607000000 96 = true := by decide +kernel
theorem row10 : test 25607000000 26825000000 96 = true := by decide +kernel
theorem row11 : test 26825000000 28314000000 72 = true := by decide +kernel
theorem row12 : test 28314000000 29948000000 48 = true := by decide +kernel
theorem row13 : test 29948000000 32334000000 48 = true := by decide +kernel
theorem row14 : test 32334000000 35771000000 48 = true := by decide +kernel
theorem row15 : test 35771000000 40540000000 48 = true := by decide +kernel
theorem row16 : test 40540000000 46702000000 48 = true := by decide +kernel
theorem row17 : test 46702000000 51000000000 48 = true := by decide +kernel

end Zolotarev.Four.Tail
