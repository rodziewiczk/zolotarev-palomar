module

public import Proof.TileCheck

@[expose] public section

/-! Kernel comparisons for 8 parameter rectangles, 928 integration panels. -/
namespace Zolotarev.Projection
set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem checkRow125 : test true 23 25 4531200000 4600000000 55 11 1 = true := by decide +kernel
theorem checkRow126 : test true 26 31 3500000000 3568700000 38 9 1 = true := by decide +kernel
theorem checkRow127 : test true 26 31 3568700000 3637500000 55 11 1 = true := by decide +kernel
theorem checkRow128 : test true 26 31 3637500000 3706200000 80 13 1 = true := by decide +kernel
theorem checkRow129 : test true 26 31 3706200000 3775000000 116 17 1 = true := by decide +kernel
theorem checkRow130 : test true 26 31 3775000000 3843700000 116 17 1 = true := by decide +kernel
theorem checkRow131 : test true 26 31 3843700000 3912500000 168 23 1 = true := by decide +kernel
theorem checkRow132 : test true 26 31 3912500000 3981200000 168 23 1 = true := by decide +kernel

end Zolotarev.Projection
