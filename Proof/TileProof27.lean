module

public import Proof.TileCheck

@[expose] public section

/-! Kernel comparisons for 4 parameter rectangles, 850 integration panels. -/
namespace Zolotarev.Projection
set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem checkRow116 : test true 23 25 4015600000 4050000000 168 23 1 = true := by decide +kernel
theorem checkRow117 : test true 23 25 4050000000 4084300000 168 23 1 = true := by decide +kernel
theorem checkRow118 : test true 23 25 4084300000 4118700000 168 23 1 = true := by decide +kernel
theorem checkRow119 : test true 23 25 4118700000 4187500000 242 31 1 = true := by decide +kernel

end Zolotarev.Projection
