module

public import Proof.TileCheck

@[expose] public section

/-! Kernel comparisons for 6 parameter rectangles, 840 integration panels. -/
namespace Zolotarev.Projection
set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem checkRow83 : test true 20 20 4462500000 4531200000 116 17 1 = true := by decide +kernel
theorem checkRow84 : test true 20 20 4531200000 4600000000 80 13 1 = true := by decide +kernel
theorem checkRow85 : test true 21 22 3500000000 3568700000 80 13 1 = true := by decide +kernel
theorem checkRow86 : test true 21 22 3568700000 3637500000 116 17 1 = true := by decide +kernel
theorem checkRow87 : test true 21 22 3637500000 3706200000 168 23 1 = true := by decide +kernel
theorem checkRow88 : test true 21 22 3706200000 3775000000 168 23 1 = true := by decide +kernel

end Zolotarev.Projection
