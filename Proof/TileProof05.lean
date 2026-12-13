module

public import Proof.TileCheck

@[expose] public section

/-! Kernel comparisons for 2 parameter rectangles, 548 integration panels. -/
namespace Zolotarev.Projection
set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem checkRow42 : test true 19 19 3843700000 3878100000 242 31 1 = true := by decide +kernel
theorem checkRow43 : test true 19 19 3878100000 3912500000 242 31 1 = true := by decide +kernel

end Zolotarev.Projection
