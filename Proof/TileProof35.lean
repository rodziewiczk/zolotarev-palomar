module

public import Proof.TileCheck

@[expose] public section

/-! Kernel comparisons for 11 parameter rectangles, 817 integration panels. -/
namespace Zolotarev.Projection
set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem checkRow181 : test true 19 24 4600000000 4650000000 116 17 1 = true := by decide +kernel
theorem checkRow182 : test true 19 24 4650000000 4700000000 116 17 1 = true := by decide +kernel
theorem checkRow183 : test true 19 24 4700000000 4800000000 116 17 1 = true := by decide +kernel
theorem checkRow184 : test true 19 24 4800000000 4900000000 55 11 1 = true := by decide +kernel
theorem checkRow185 : test true 19 24 4900000000 5000000000 26 7 1 = true := by decide +kernel
theorem checkRow186 : test true 25 43 4600000000 4700000000 80 13 12 = true := by decide +kernel
theorem checkRow187 : test true 25 43 4700000000 4800000000 38 9 12 = true := by decide +kernel
theorem checkRow188 : test true 25 43 4800000000 5000000000 26 7 12 = true := by decide +kernel
theorem checkRow189 : test true 44 90 4600000000 5000000000 26 7 12 = true := by decide +kernel
theorem checkRow190 : test true 91 192 4600000000 5000000000 12 6 12 = true := by decide +kernel
theorem checkRow191 : test true 193 0 4600000000 5000000000 12 6 12 = true := by decide +kernel

end Zolotarev.Projection
