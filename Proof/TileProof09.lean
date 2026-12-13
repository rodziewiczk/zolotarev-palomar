module

public import Proof.TileCheck

@[expose] public section

/-! Kernel comparisons for 2 parameter rectangles, 784 integration panels. -/
namespace Zolotarev.Projection
set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem checkRow50 : test true 19 19 4118700000 4153100000 348 43 1 = true := by decide +kernel
theorem checkRow51 : test true 19 19 4153100000 4187500000 348 43 1 = true := by decide +kernel

end Zolotarev.Projection
