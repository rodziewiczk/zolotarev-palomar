module

public import Proof.SevenGrid

@[expose] public section

namespace Zolotarev.Eight.Tail
open Seven.Grid

set_option maxHeartbeats 0
set_option maxRecDepth 8192

def test := checkAt 8 282843 40601

theorem row0 : test 21300000000 21471000000 576 = true := by decide +kernel
theorem row1 : test 21471000000 21659000000 528 = true := by decide +kernel
theorem row2 : test 21659000000 21865000000 480 = true := by decide +kernel
theorem row3 : test 21865000000 22089000000 432 = true := by decide +kernel
theorem row4 : test 22089000000 22330000000 384 = true := by decide +kernel
theorem row5 : test 22330000000 22584000000 336 = true := by decide +kernel
theorem row6 : test 22584000000 22889000000 336 = true := by decide +kernel
theorem row7 : test 22889000000 23237000000 312 = true := by decide +kernel
theorem row8 : test 23237000000 23605000000 264 = true := by decide +kernel
theorem row9 : test 23605000000 24019000000 240 = true := by decide +kernel
theorem row10 : test 24019000000 24484000000 216 = true := by decide +kernel
theorem row11 : test 24484000000 25005000000 192 = true := by decide +kernel
theorem row12 : test 25005000000 25585000000 168 = true := by decide +kernel
theorem row13 : test 25585000000 26321000000 168 = true := by decide +kernel
theorem row14 : test 26321000000 27166000000 144 = true := by decide +kernel
theorem row15 : test 27166000000 28127000000 120 = true := by decide +kernel
theorem row16 : test 28127000000 29406000000 120 = true := by decide +kernel
theorem row17 : test 29406000000 30925000000 96 = true := by decide +kernel
theorem row18 : test 30925000000 32667000000 72 = true := by decide +kernel
theorem row19 : test 32667000000 35171000000 72 = true := by decide +kernel
theorem row20 : test 35171000000 38095000000 48 = true := by decide +kernel
theorem row21 : test 38095000000 42546000000 48 = true := by decide +kernel
theorem row22 : test 42546000000 49382000000 48 = true := by decide +kernel
theorem row23 : test 49382000000 59507000000 48 = true := by decide +kernel
theorem row24 : test 59507000000 70000000000 48 = true := by decide +kernel

end Zolotarev.Eight.Tail
