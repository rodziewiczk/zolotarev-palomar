module

public import Proof.TileCheck

@[expose] public section

/-! Kernel comparisons for 4 parameter rectangles, 850 integration panels. -/
namespace Zolotarev.Projection
set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem checkRow66 : test true 20 20 3809300000 3843700000 168 23 1 = true := by decide +kernel
theorem checkRow67 : test true 20 20 3843700000 3878100000 168 23 1 = true := by decide +kernel
theorem checkRow68 : test true 20 20 3878100000 3912500000 168 23 1 = true := by decide +kernel
theorem checkRow69 : test true 20 20 3912500000 3946800000 242 31 1 = true := by decide +kernel

end Zolotarev.Projection
