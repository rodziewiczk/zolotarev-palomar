module

public import Proof.TileCheck

@[expose] public section

/-! Kernel comparisons for 3 parameter rectangles, 822 integration panels. -/
namespace Zolotarev.Projection
set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem checkRow73 : test true 20 20 4050000000 4084300000 242 31 1 = true := by decide +kernel
theorem checkRow74 : test true 20 20 4084300000 4118700000 242 31 1 = true := by decide +kernel
theorem checkRow75 : test true 20 20 4118700000 4153100000 242 31 1 = true := by decide +kernel

end Zolotarev.Projection
