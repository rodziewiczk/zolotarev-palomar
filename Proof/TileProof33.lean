module

public import Proof.TileCheck

@[expose] public section

/-! Kernel comparisons for 11 parameter rectangles, 886 integration panels. -/
namespace Zolotarev.Projection
set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem checkRow158 : test true 44 70 4050000000 4118700000 80 13 12 = true := by decide +kernel
theorem checkRow159 : test true 44 70 4118700000 4187500000 80 13 12 = true := by decide +kernel
theorem checkRow160 : test true 44 70 4187500000 4256200000 80 13 12 = true := by decide +kernel
theorem checkRow161 : test true 44 70 4256200000 4325000000 55 11 12 = true := by decide +kernel
theorem checkRow162 : test true 44 70 4325000000 4462500000 55 11 12 = true := by decide +kernel
theorem checkRow163 : test true 44 70 4462500000 4600000000 26 7 12 = true := by decide +kernel
theorem checkRow164 : test true 71 132 3500000000 3775000000 26 7 12 = true := by decide +kernel
theorem checkRow165 : test true 71 132 3775000000 3912500000 18 7 12 = true := by decide +kernel
theorem checkRow166 : test true 71 132 3912500000 4050000000 55 11 12 = true := by decide +kernel
theorem checkRow167 : test true 71 132 4050000000 4118700000 80 13 12 = true := by decide +kernel
theorem checkRow168 : test true 71 132 4118700000 4187500000 80 13 12 = true := by decide +kernel

end Zolotarev.Projection
