module

public import Proof.TileCheck

@[expose] public section

/-! Kernel comparisons for 18 parameter rectangles, 888 integration panels. -/
namespace Zolotarev.Projection
set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem checkRow200 : test false 33 54 5150000000 5300000000 55 7 7 = true := by decide +kernel
theorem checkRow201 : test false 55 100 5000000000 5150000000 80 8 7 = true := by decide +kernel
theorem checkRow202 : test false 55 100 5150000000 5300000000 38 6 7 = true := by decide +kernel
theorem checkRow203 : test false 101 200 5000000000 5150000000 55 7 7 = true := by decide +kernel
theorem checkRow204 : test false 101 200 5150000000 5300000000 38 6 7 = true := by decide +kernel
theorem checkRow205 : test false 201 512 5000000000 5150000000 55 7 7 = true := by decide +kernel
theorem checkRow206 : test false 201 512 5150000000 5300000000 26 5 7 = true := by decide +kernel
theorem checkRow207 : test false 513 0 5000000000 5150000000 55 7 7 = true := by decide +kernel
theorem checkRow208 : test false 513 0 5150000000 5300000000 38 6 7 = true := by decide +kernel
theorem checkRow209 : test false 19 27 5300000000 5498100000 55 7 1 = true := by decide +kernel
theorem checkRow210 : test false 19 27 5498100000 5696200000 38 6 1 = true := by decide +kernel
theorem checkRow211 : test false 19 27 5696200000 6092500000 38 6 1 = true := by decide +kernel
theorem checkRow212 : test false 19 27 6092500000 6488700000 26 5 1 = true := by decide +kernel
theorem checkRow213 : test false 19 27 6488700000 6885000000 18 5 1 = true := by decide +kernel
theorem checkRow214 : test false 19 27 6885000000 7281200000 18 5 1 = true := by decide +kernel
theorem checkRow215 : test false 19 27 7281200000 7677500000 18 5 1 = true := by decide +kernel
theorem checkRow216 : test false 19 27 7677500000 8073700000 18 5 1 = true := by decide +kernel
theorem checkRow217 : test false 19 27 8073700000 8470000000 38 6 1 = true := by decide +kernel

end Zolotarev.Projection
