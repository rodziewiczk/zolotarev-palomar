module

public import Proof.TileCheck

@[expose] public section

/-! Kernel comparisons for 19 parameter rectangles, 638 integration panels. -/
namespace Zolotarev.Projection
set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem checkRow218 : test false 28 57 5300000000 5498100000 55 7 7 = true := by decide +kernel
theorem checkRow219 : test false 28 57 5498100000 5696200000 38 6 7 = true := by decide +kernel
theorem checkRow220 : test false 28 57 5696200000 6092500000 26 5 7 = true := by decide +kernel
theorem checkRow221 : test false 28 57 6092500000 6488700000 18 5 7 = true := by decide +kernel
theorem checkRow222 : test false 28 57 6488700000 6885000000 18 5 7 = true := by decide +kernel
theorem checkRow223 : test false 28 57 6885000000 7677500000 18 5 7 = true := by decide +kernel
theorem checkRow224 : test false 28 57 7677500000 8073700000 12 4 7 = true := by decide +kernel
theorem checkRow225 : test false 28 57 8073700000 8470000000 18 5 7 = true := by decide +kernel
theorem checkRow226 : test false 58 150 5300000000 5696200000 38 6 7 = true := by decide +kernel
theorem checkRow227 : test false 58 150 5696200000 6092500000 18 5 7 = true := by decide +kernel
theorem checkRow228 : test false 58 150 6092500000 6885000000 18 5 7 = true := by decide +kernel
theorem checkRow229 : test false 58 150 6885000000 7677500000 12 4 7 = true := by decide +kernel
theorem checkRow230 : test false 58 150 7677500000 8470000000 18 5 7 = true := by decide +kernel
theorem checkRow231 : test false 151 0 5300000000 5696200000 38 6 7 = true := by decide +kernel
theorem checkRow232 : test false 151 0 5696200000 6092500000 18 5 7 = true := by decide +kernel
theorem checkRow233 : test false 151 0 6092500000 6885000000 12 4 7 = true := by decide +kernel
theorem checkRow234 : test false 151 0 6885000000 7677500000 12 4 7 = true := by decide +kernel
theorem checkRow235 : test false 151 0 7677500000 8073700000 12 4 7 = true := by decide +kernel
theorem checkRow236 : test false 151 0 8073700000 8470000000 12 4 7 = true := by decide +kernel

end Zolotarev.Projection
