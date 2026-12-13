module

public import Proof.TileCheck

@[expose] public section

/-! Kernel comparisons for 12 parameter rectangles, 930 integration panels. -/
namespace Zolotarev.Projection
set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem checkRow169 : test true 71 132 4187500000 4256200000 80 13 12 = true := by decide +kernel
theorem checkRow170 : test true 71 132 4256200000 4325000000 55 11 12 = true := by decide +kernel
theorem checkRow171 : test true 71 132 4325000000 4462500000 38 9 12 = true := by decide +kernel
theorem checkRow172 : test true 71 132 4462500000 4600000000 12 6 12 = true := by decide +kernel
theorem checkRow173 : test true 133 0 3500000000 3775000000 12 6 12 = true := by decide +kernel
theorem checkRow174 : test true 133 0 3775000000 3912500000 18 7 12 = true := by decide +kernel
theorem checkRow175 : test true 133 0 3912500000 4050000000 38 9 12 = true := by decide +kernel
theorem checkRow176 : test true 133 0 4050000000 4118700000 80 13 12 = true := by decide +kernel
theorem checkRow177 : test true 133 0 4118700000 4187500000 116 17 12 = true := by decide +kernel
theorem checkRow178 : test true 133 0 4187500000 4256200000 116 17 12 = true := by decide +kernel
theorem checkRow179 : test true 133 0 4256200000 4325000000 55 11 12 = true := by decide +kernel
theorem checkRow180 : test true 133 0 4325000000 4600000000 38 9 12 = true := by decide +kernel

end Zolotarev.Projection
