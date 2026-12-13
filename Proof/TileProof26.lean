module

public import Proof.TileCheck

@[expose] public section

/-! Kernel comparisons for 3 parameter rectangles, 740 integration panels. -/
namespace Zolotarev.Projection
set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem checkRow113 : test true 23 25 3843700000 3912500000 242 31 1 = true := by decide +kernel
theorem checkRow114 : test true 23 25 3912500000 3981200000 242 31 1 = true := by decide +kernel
theorem checkRow115 : test true 23 25 3981200000 4015600000 168 23 1 = true := by decide +kernel

end Zolotarev.Projection
