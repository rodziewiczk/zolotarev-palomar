module

public import Proof.TileCheck

@[expose] public section

/-! Kernel comparisons for 5 parameter rectangles, 902 integration panels. -/
namespace Zolotarev.Projection
set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem checkRow133 : test true 26 31 3981200000 4050000000 168 23 1 = true := by decide +kernel
theorem checkRow134 : test true 26 31 4050000000 4118700000 168 23 1 = true := by decide +kernel
theorem checkRow135 : test true 26 31 4118700000 4187500000 168 23 1 = true := by decide +kernel
theorem checkRow136 : test true 26 31 4187500000 4256200000 168 23 1 = true := by decide +kernel
theorem checkRow137 : test true 26 31 4256200000 4325000000 116 17 1 = true := by decide +kernel

end Zolotarev.Projection
