module

public import Proof.TileCheck

@[expose] public section

/-! Kernel comparisons for 2 parameter rectangles, 784 integration panels. -/
namespace Zolotarev.Projection
set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem checkRow46 : test true 19 19 3981200000 4015600000 348 43 1 = true := by decide +kernel
theorem checkRow47 : test true 19 19 4015600000 4050000000 348 43 1 = true := by decide +kernel

end Zolotarev.Projection
