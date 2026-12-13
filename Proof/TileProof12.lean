module

public import Proof.TileCheck

@[expose] public section

/-! Kernel comparisons for 5 parameter rectangles, 886 integration panels. -/
namespace Zolotarev.Projection
set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem checkRow57 : test true 19 19 4359300000 4393700000 168 23 1 = true := by decide +kernel
theorem checkRow58 : test true 19 19 4393700000 4462500000 242 31 1 = true := by decide +kernel
theorem checkRow59 : test true 19 19 4462500000 4531200000 168 23 1 = true := by decide +kernel
theorem checkRow60 : test true 19 19 4531200000 4600000000 116 17 1 = true := by decide +kernel
theorem checkRow61 : test true 20 20 3500000000 3568700000 80 13 1 = true := by decide +kernel

end Zolotarev.Projection
