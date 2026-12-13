module

public import Proof.TileCheck

@[expose] public section

/-! Kernel comparisons for 4 parameter rectangles, 850 integration panels. -/
namespace Zolotarev.Projection
set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem checkRow89 : test true 21 22 3775000000 3843700000 242 31 1 = true := by decide +kernel
theorem checkRow90 : test true 21 22 3843700000 3878100000 168 23 1 = true := by decide +kernel
theorem checkRow91 : test true 21 22 3878100000 3912500000 168 23 1 = true := by decide +kernel
theorem checkRow92 : test true 21 22 3912500000 3946800000 168 23 1 = true := by decide +kernel

end Zolotarev.Projection
