module

public import Proof.SevenPriceGrid

@[expose] public section

/-! Numeric subintervals for the scalar Fourier comparison. -/

namespace Zolotarev.Seven.Tariff

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem ticket14 : checked 23365000000 23755000000 125 2608074278 1241282377 0 = true := by decide +kernel
theorem ticket20 : checked 25513000000 25812000000 200 2734626080 1282379970 0 = true := by decide +kernel
theorem ticket30 : checked 27458000000 27670000000 300 2823267350 1279076804 0 = true := by decide +kernel
theorem ticket37 : checked 28622000000 28745000000 450 2850470530 1253470115 0 = true := by decide +kernel
theorem ticket48 : checked 29751000000 29831000000 700 2878847414 1227034526 0 = true := by decide +kernel
theorem ticket55 : checked 30293000000 30362000000 800 2892778221 1213940525 0 = true := by decide +kernel
theorem ticket59 : checked 30585000000 30657000000 900 2900473653 1206697419 0 = true := by decide +kernel
theorem ticket64 : checked 30940000000 31011000000 900 2909723625 1197958053 0 = true := by decide +kernel
theorem ticket70 : checked 31373000000 31400000000 550 2919268578 1187470308 0 = true := by decide +kernel

end Zolotarev.Seven.Tariff
