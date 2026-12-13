module

public import Proof.TileCheck

@[expose] public section

/-! Kernel comparisons for 3 parameter rectangles, 822 integration panels. -/
namespace Zolotarev.Projection
set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem checkRow93 : test true 21 22 3946800000 3981200000 242 31 1 = true := by decide +kernel
theorem checkRow94 : test true 21 22 3981200000 4015600000 242 31 1 = true := by decide +kernel
theorem checkRow95 : test true 21 22 4015600000 4050000000 242 31 1 = true := by decide +kernel

end Zolotarev.Projection
