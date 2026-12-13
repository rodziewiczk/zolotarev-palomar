module

public import Proof.SevenPriceGrid

@[expose] public section

/-! Numeric subintervals for the scalar Fourier comparison. -/

namespace Zolotarev.Seven.Tariff

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem ticket3 : checked 20804000000 20987000000 300 2225698573 969059885 816155087 = true := by decide +kernel
theorem ticket10 : checked 21513000000 21560000000 1250 2229638235 968404759 813256066 = true := by decide +kernel
theorem ticket12 : checked 22300000000 22935000000 100 2597714470 1251205513 0 = true := by decide +kernel
theorem ticket23 : checked 26273000000 26454000000 250 2748683297 1269333518 0 = true := by decide +kernel
theorem ticket24 : checked 26454000000 26632000000 300 2752452861 1265630486 0 = true := by decide +kernel
theorem ticket43 : checked 29298000000 29393000000 600 2867394858 1237804229 0 = true := by decide +kernel
theorem ticket50 : checked 29907000000 29985000000 750 2882872004 1223251701 0 = true := by decide +kernel
theorem ticket68 : checked 31221000000 31296000000 900 2917132268 1190955954 0 = true := by decide +kernel

end Zolotarev.Seven.Tariff
