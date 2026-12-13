module

public import Proof.TileCheck

@[expose] public section

/-! Kernel comparisons for 3 parameter rectangles, 658 integration panels. -/
namespace Zolotarev.Projection
set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem checkRow39 : test true 19 19 3740600000 3775000000 168 23 1 = true := by decide +kernel
theorem checkRow40 : test true 19 19 3775000000 3809300000 168 23 1 = true := by decide +kernel
theorem checkRow41 : test true 19 19 3809300000 3843700000 242 31 1 = true := by decide +kernel

end Zolotarev.Projection
