module

public import Proof.TileCheck

@[expose] public section

/-! Kernel comparisons for 3 parameter rectangles, 822 integration panels. -/
namespace Zolotarev.Projection
set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem checkRow70 : test true 20 20 3946800000 3981200000 242 31 1 = true := by decide +kernel
theorem checkRow71 : test true 20 20 3981200000 4015600000 242 31 1 = true := by decide +kernel
theorem checkRow72 : test true 20 20 4015600000 4050000000 242 31 1 = true := by decide +kernel

end Zolotarev.Projection
