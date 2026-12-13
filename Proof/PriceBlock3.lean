module

public import Proof.SevenPriceGrid

@[expose] public section

/-! Numeric subintervals for the scalar Fourier comparison. -/

namespace Zolotarev.Seven.Tariff

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem ticket5 : checked 21127000000 21234000000 400 2227347607 968596105 814902774 = true := by decide +kernel
theorem ticket6 : checked 21234000000 21326000000 500 2227976976 968594171 814418850 = true := by decide +kernel
theorem ticket18 : checked 24856000000 25232000000 150 2723308257 1293273562 0 = true := by decide +kernel
theorem ticket19 : checked 25232000000 25513000000 150 2728908348 1287670725 0 = true := by decide +kernel
theorem ticket33 : checked 28032000000 28189000000 350 2836361319 1266840984 0 = true := by decide +kernel
theorem ticket34 : checked 28189000000 28346000000 400 2840219350 1263130005 0 = true := by decide +kernel
theorem ticket54 : checked 30213000000 30293000000 900 2890914940 1215714504 0 = true := by decide +kernel
theorem ticket60 : checked 30657000000 30728000000 900 2902292115 1204910264 0 = true := by decide +kernel
theorem ticket69 : checked 31296000000 31373000000 900 2919155879 1189092204 0 = true := by decide +kernel

end Zolotarev.Seven.Tariff
