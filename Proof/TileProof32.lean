module

public import Proof.TileCheck

@[expose] public section

/-! Kernel comparisons for 11 parameter rectangles, 903 integration panels. -/
namespace Zolotarev.Projection
set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem checkRow147 : test true 32 43 4050000000 4118700000 80 13 12 = true := by decide +kernel
theorem checkRow148 : test true 32 43 4118700000 4187500000 80 13 12 = true := by decide +kernel
theorem checkRow149 : test true 32 43 4187500000 4256200000 80 13 12 = true := by decide +kernel
theorem checkRow150 : test true 32 43 4256200000 4325000000 80 13 12 = true := by decide +kernel
theorem checkRow151 : test true 32 43 4325000000 4462500000 80 13 12 = true := by decide +kernel
theorem checkRow152 : test true 32 43 4462500000 4600000000 55 11 12 = true := by decide +kernel
theorem checkRow153 : test true 44 70 3500000000 3637500000 26 7 12 = true := by decide +kernel
theorem checkRow154 : test true 44 70 3637500000 3775000000 38 9 12 = true := by decide +kernel
theorem checkRow155 : test true 44 70 3775000000 3912500000 38 9 12 = true := by decide +kernel
theorem checkRow156 : test true 44 70 3912500000 3981200000 38 9 12 = true := by decide +kernel
theorem checkRow157 : test true 44 70 3981200000 4050000000 55 11 12 = true := by decide +kernel

end Zolotarev.Projection
