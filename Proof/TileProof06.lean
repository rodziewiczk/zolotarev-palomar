module

public import Proof.TileCheck

@[expose] public section

/-! Kernel comparisons for 2 parameter rectangles, 784 integration panels. -/
namespace Zolotarev.Projection
set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem checkRow44 : test true 19 19 3912500000 3946800000 348 43 1 = true := by decide +kernel
theorem checkRow45 : test true 19 19 3946800000 3981200000 348 43 1 = true := by decide +kernel

end Zolotarev.Projection
