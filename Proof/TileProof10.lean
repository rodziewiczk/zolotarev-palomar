module

public import Proof.TileCheck

@[expose] public section

/-! Kernel comparisons for 2 parameter rectangles, 784 integration panels. -/
namespace Zolotarev.Projection
set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem checkRow52 : test true 19 19 4187500000 4221800000 348 43 1 = true := by decide +kernel
theorem checkRow53 : test true 19 19 4221800000 4256200000 348 43 1 = true := by decide +kernel

end Zolotarev.Projection
