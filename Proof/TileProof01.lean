module

public import Proof.TileCheck

@[expose] public section

/-! Kernel comparisons for 14 parameter rectangles, 884 integration panels. -/
namespace Zolotarev.Projection
set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem checkRow1 : test true 19 24 1530000000 1653100000 55 11 1 = true := by decide +kernel
theorem checkRow2 : test true 19 24 1653100000 1776200000 55 11 1 = true := by decide +kernel
theorem checkRow3 : test true 19 24 1776200000 1899300000 38 9 1 = true := by decide +kernel
theorem checkRow4 : test true 19 24 1899300000 2022500000 26 7 1 = true := by decide +kernel
theorem checkRow5 : test true 19 24 2022500000 2268700000 55 11 1 = true := by decide +kernel
theorem checkRow6 : test true 19 24 2268700000 2515000000 26 7 1 = true := by decide +kernel
theorem checkRow7 : test true 19 24 2515000000 2761200000 26 7 1 = true := by decide +kernel
theorem checkRow8 : test true 19 24 2761200000 3007500000 26 7 1 = true := by decide +kernel
theorem checkRow9 : test true 19 24 3007500000 3253700000 55 11 1 = true := by decide +kernel
theorem checkRow10 : test true 19 24 3253700000 3376800000 38 9 1 = true := by decide +kernel
theorem checkRow11 : test true 19 24 3376800000 3438400000 55 11 1 = true := by decide +kernel
theorem checkRow12 : test true 19 24 3438400000 3500000000 80 13 1 = true := by decide +kernel
theorem checkRow13 : test true 25 43 1530000000 1653100000 116 17 12 = true := by decide +kernel
theorem checkRow14 : test true 25 43 1653100000 1776200000 55 11 12 = true := by decide +kernel

end Zolotarev.Projection
