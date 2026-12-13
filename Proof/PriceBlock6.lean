module

public import Proof.SevenPriceGrid

@[expose] public section

/-! Numeric subintervals for the scalar Fourier comparison. -/

namespace Zolotarev.Seven.Tariff

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem ticket16 : checked 24000000000 24438000000 100 2709460590 1305980805 0 = true := by decide +kernel
theorem ticket27 : checked 26934000000 27000000000 300 2759535404 1254540933 0 = true := by decide +kernel
theorem ticket29 : checked 27250000000 27458000000 250 2818199698 1283813187 0 = true := by decide +kernel
theorem ticket36 : checked 28484000000 28622000000 450 2847254518 1256482928 0 = true := by decide +kernel
theorem ticket41 : checked 29093000000 29195000000 550 2862167931 1242585036 0 = true := by decide +kernel
theorem ticket47 : checked 29667000000 29751000000 700 2876619786 1228928228 0 = true := by decide +kernel
theorem ticket53 : checked 30140000000 30213000000 800 2888737287 1217542478 0 = true := by decide +kernel
theorem ticket58 : checked 30512000000 30585000000 900 2898583538 1208476912 0 = true := by decide +kernel
theorem ticket63 : checked 30869000000 30940000000 900 2907922794 1199746264 0 = true := by decide +kernel

end Zolotarev.Seven.Tariff
