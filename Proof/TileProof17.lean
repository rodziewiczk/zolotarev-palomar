module

public import Proof.TileCheck

@[expose] public section

/-! Kernel comparisons for 3 parameter rectangles, 822 integration panels. -/
namespace Zolotarev.Projection
set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem checkRow76 : test true 20 20 4153100000 4187500000 242 31 1 = true := by decide +kernel
theorem checkRow77 : test true 20 20 4187500000 4221800000 242 31 1 = true := by decide +kernel
theorem checkRow78 : test true 20 20 4221800000 4256200000 242 31 1 = true := by decide +kernel

end Zolotarev.Projection
