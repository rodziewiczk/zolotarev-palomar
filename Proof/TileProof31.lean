module

public import Proof.TileCheck

@[expose] public section

/-! Kernel comparisons for 9 parameter rectangles, 898 integration panels. -/
namespace Zolotarev.Projection
set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem checkRow138 : test true 26 31 4325000000 4393700000 116 17 1 = true := by decide +kernel
theorem checkRow139 : test true 26 31 4393700000 4462500000 80 13 1 = true := by decide +kernel
theorem checkRow140 : test true 26 31 4462500000 4600000000 80 13 1 = true := by decide +kernel
theorem checkRow141 : test true 32 43 3500000000 3637500000 55 11 12 = true := by decide +kernel
theorem checkRow142 : test true 32 43 3637500000 3775000000 80 13 12 = true := by decide +kernel
theorem checkRow143 : test true 32 43 3775000000 3843700000 55 11 12 = true := by decide +kernel
theorem checkRow144 : test true 32 43 3843700000 3912500000 80 13 12 = true := by decide +kernel
theorem checkRow145 : test true 32 43 3912500000 3981200000 80 13 12 = true := by decide +kernel
theorem checkRow146 : test true 32 43 3981200000 4050000000 80 13 12 = true := by decide +kernel

end Zolotarev.Projection
