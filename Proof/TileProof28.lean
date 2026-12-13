module

public import Proof.TileCheck

@[expose] public section

/-! Kernel comparisons for 5 parameter rectangles, 886 integration panels. -/
namespace Zolotarev.Projection
set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem checkRow120 : test true 23 25 4187500000 4256200000 242 31 1 = true := by decide +kernel
theorem checkRow121 : test true 23 25 4256200000 4325000000 168 23 1 = true := by decide +kernel
theorem checkRow122 : test true 23 25 4325000000 4393700000 168 23 1 = true := by decide +kernel
theorem checkRow123 : test true 23 25 4393700000 4462500000 116 17 1 = true := by decide +kernel
theorem checkRow124 : test true 23 25 4462500000 4531200000 80 13 1 = true := by decide +kernel

end Zolotarev.Projection
