module

public import Proof.TileCheck

@[expose] public section

/-! Kernel comparisons for 4 parameter rectangles, 792 integration panels. -/
namespace Zolotarev.Projection
set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem checkRow62 : test true 20 20 3568700000 3637500000 116 17 1 = true := by decide +kernel
theorem checkRow63 : test true 20 20 3637500000 3706200000 168 23 1 = true := by decide +kernel
theorem checkRow64 : test true 20 20 3706200000 3775000000 242 31 1 = true := by decide +kernel
theorem checkRow65 : test true 20 20 3775000000 3809300000 168 23 1 = true := by decide +kernel

end Zolotarev.Projection
