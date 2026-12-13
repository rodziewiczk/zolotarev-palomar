module

public import Proof.TileCheck

@[expose] public section

/-! Kernel comparisons for 7 parameter rectangles, 849 integration panels. -/
namespace Zolotarev.Projection
set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem checkRow106 : test true 21 22 4462500000 4531200000 116 17 1 = true := by decide +kernel
theorem checkRow107 : test true 21 22 4531200000 4600000000 80 13 1 = true := by decide +kernel
theorem checkRow108 : test true 23 25 3500000000 3568700000 55 11 1 = true := by decide +kernel
theorem checkRow109 : test true 23 25 3568700000 3637500000 80 13 1 = true := by decide +kernel
theorem checkRow110 : test true 23 25 3637500000 3706200000 116 17 1 = true := by decide +kernel
theorem checkRow111 : test true 23 25 3706200000 3775000000 116 17 1 = true := by decide +kernel
theorem checkRow112 : test true 23 25 3775000000 3843700000 168 23 1 = true := by decide +kernel

end Zolotarev.Projection
