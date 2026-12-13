module

public import Proof.TileCheck

@[expose] public section

/-! Kernel comparisons for 3 parameter rectangles, 740 integration panels. -/
namespace Zolotarev.Projection
set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem checkRow99 : test true 21 22 4153100000 4187500000 242 31 1 = true := by decide +kernel
theorem checkRow100 : test true 21 22 4187500000 4221800000 242 31 1 = true := by decide +kernel
theorem checkRow101 : test true 21 22 4221800000 4256200000 168 23 1 = true := by decide +kernel

end Zolotarev.Projection
