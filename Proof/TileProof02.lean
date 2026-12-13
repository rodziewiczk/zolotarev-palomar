module

public import Proof.TileCheck

@[expose] public section

/-! Kernel comparisons for 20 parameter rectangles, 852 integration panels. -/
namespace Zolotarev.Projection
set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem checkRow15 : test true 25 43 1776200000 2022500000 55 11 12 = true := by decide +kernel
theorem checkRow16 : test true 25 43 2022500000 2268700000 26 7 12 = true := by decide +kernel
theorem checkRow17 : test true 25 43 2268700000 2515000000 18 7 12 = true := by decide +kernel
theorem checkRow18 : test true 25 43 2515000000 2761200000 18 7 12 = true := by decide +kernel
theorem checkRow19 : test true 25 43 2761200000 3007500000 18 7 12 = true := by decide +kernel
theorem checkRow20 : test true 25 43 3007500000 3253700000 26 7 12 = true := by decide +kernel
theorem checkRow21 : test true 25 43 3253700000 3376800000 26 7 12 = true := by decide +kernel
theorem checkRow22 : test true 25 43 3376800000 3500000000 55 11 12 = true := by decide +kernel
theorem checkRow23 : test true 44 90 1530000000 1776200000 18 7 12 = true := by decide +kernel
theorem checkRow24 : test true 44 90 1776200000 2022500000 12 6 12 = true := by decide +kernel
theorem checkRow25 : test true 44 90 2022500000 2515000000 12 6 12 = true := by decide +kernel
theorem checkRow26 : test true 44 90 2515000000 3007500000 12 6 12 = true := by decide +kernel
theorem checkRow27 : test true 44 90 3007500000 3253700000 12 6 12 = true := by decide +kernel
theorem checkRow28 : test true 44 90 3253700000 3500000000 18 7 12 = true := by decide +kernel
theorem checkRow29 : test false 91 0 1530000000 1776200000 26 5 7 = true := by decide +kernel
theorem checkRow30 : test false 91 0 1776200000 2022500000 26 5 7 = true := by decide +kernel
theorem checkRow31 : test false 91 0 2022500000 2268700000 38 6 7 = true := by decide +kernel
theorem checkRow32 : test false 91 0 2268700000 2515000000 55 7 7 = true := by decide +kernel
theorem checkRow33 : test true 91 0 2515000000 3007500000 12 6 12 = true := by decide +kernel
theorem checkRow34 : test true 91 0 3007500000 3500000000 12 6 12 = true := by decide +kernel

end Zolotarev.Projection
