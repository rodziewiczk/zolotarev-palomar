module

public import Proof.TileCheck

@[expose] public section

/-! Kernel comparisons for 4 parameter rectangles, 850 integration panels. -/
namespace Zolotarev.Projection
set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem checkRow102 : test true 21 22 4256200000 4290600000 168 23 1 = true := by decide +kernel
theorem checkRow103 : test true 21 22 4290600000 4325000000 168 23 1 = true := by decide +kernel
theorem checkRow104 : test true 21 22 4325000000 4393700000 242 31 1 = true := by decide +kernel
theorem checkRow105 : test true 21 22 4393700000 4462500000 168 23 1 = true := by decide +kernel

end Zolotarev.Projection
