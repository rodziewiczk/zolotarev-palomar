module

public import Proof.TileCheck

@[expose] public section

/-! Kernel comparisons for 8 parameter rectangles, 905 integration panels. -/
namespace Zolotarev.Projection
set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem checkRow192 : test false 19 23 5000000000 5075000000 168 13 1 = true := by decide +kernel
theorem checkRow193 : test false 19 23 5075000000 5150000000 116 10 1 = true := by decide +kernel
theorem checkRow194 : test false 19 23 5150000000 5300000000 80 8 1 = true := by decide +kernel
theorem checkRow195 : test false 24 32 5000000000 5075000000 116 10 1 = true := by decide +kernel
theorem checkRow196 : test false 24 32 5075000000 5150000000 80 8 1 = true := by decide +kernel
theorem checkRow197 : test false 24 32 5150000000 5300000000 55 7 1 = true := by decide +kernel
theorem checkRow198 : test false 33 54 5000000000 5075000000 116 10 7 = true := by decide +kernel
theorem checkRow199 : test false 33 54 5075000000 5150000000 80 8 7 = true := by decide +kernel

end Zolotarev.Projection
