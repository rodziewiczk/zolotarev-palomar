module

public import Proof.TileCheck

@[expose] public section

/-! Kernel comparisons for 2 parameter rectangles, 784 integration panels. -/
namespace Zolotarev.Projection
set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem checkRow48 : test true 19 19 4050000000 4084300000 348 43 1 = true := by decide +kernel
theorem checkRow49 : test true 19 19 4084300000 4118700000 348 43 1 = true := by decide +kernel

end Zolotarev.Projection
