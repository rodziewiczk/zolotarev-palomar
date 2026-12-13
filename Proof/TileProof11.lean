module

public import Proof.TileCheck

@[expose] public section

/-! Kernel comparisons for 3 parameter rectangles, 822 integration panels. -/
namespace Zolotarev.Projection
set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem checkRow54 : test true 19 19 4256200000 4290600000 242 31 1 = true := by decide +kernel
theorem checkRow55 : test true 19 19 4290600000 4325000000 242 31 1 = true := by decide +kernel
theorem checkRow56 : test true 19 19 4325000000 4359300000 242 31 1 = true := by decide +kernel

end Zolotarev.Projection
