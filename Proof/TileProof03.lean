module

public import Proof.TileCheck

@[expose] public section

/-! Kernel comparisons for 4 parameter rectangles, 792 integration panels. -/
namespace Zolotarev.Projection
set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem checkRow35 : test true 19 19 3500000000 3568700000 116 17 1 = true := by decide +kernel
theorem checkRow36 : test true 19 19 3568700000 3637500000 168 23 1 = true := by decide +kernel
theorem checkRow37 : test true 19 19 3637500000 3706200000 242 31 1 = true := by decide +kernel
theorem checkRow38 : test true 19 19 3706200000 3740600000 168 23 1 = true := by decide +kernel

end Zolotarev.Projection
