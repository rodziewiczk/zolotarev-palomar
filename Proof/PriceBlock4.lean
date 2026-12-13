module

public import Proof.SevenPriceGrid

@[expose] public section

/-! Numeric subintervals for the scalar Fourier comparison. -/

namespace Zolotarev.Seven.Tariff

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem ticket13 : checked 22935000000 23365000000 100 2603383349 1245702873 0 = true := by decide +kernel
theorem ticket25 : checked 26632000000 26799000000 350 2756132634 1262073521 0 = true := by decide +kernel
theorem ticket28 : checked 27000000000 27250000000 250 2813064820 1288711561 0 = true := by decide +kernel
theorem ticket32 : checked 27850000000 28032000000 350 2832418175 1270708613 0 = true := by decide +kernel
theorem ticket44 : checked 29393000000 29481000000 600 2869707065 1235617576 0 = true := by decide +kernel
theorem ticket45 : checked 29481000000 29577000000 700 2872101590 1233301500 0 = true := by decide +kernel
theorem ticket51 : checked 29985000000 30064000000 800 2884814053 1221241395 0 = true := by decide +kernel
theorem ticket56 : checked 30362000000 30438000000 900 2894733905 1212124774 0 = true := by decide +kernel
theorem ticket61 : checked 30728000000 30799000000 900 2904220501 1203210648 0 = true := by decide +kernel

end Zolotarev.Seven.Tariff
