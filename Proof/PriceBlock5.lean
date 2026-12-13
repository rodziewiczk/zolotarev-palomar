module

public import Proof.SevenPriceGrid

@[expose] public section

/-! Numeric subintervals for the scalar Fourier comparison. -/

namespace Zolotarev.Seven.Tariff

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem ticket4 : checked 20987000000 21127000000 350 2226517931 968725141 815343307 = true := by decide +kernel
theorem ticket15 : checked 23755000000 24000000000 125 2608074278 1232089352 0 = true := by decide +kernel
theorem ticket21 : checked 25812000000 26042000000 200 2739745063 1277691366 0 = true := by decide +kernel
theorem ticket31 : checked 27670000000 27850000000 300 2827795800 1274754500 0 = true := by decide +kernel
theorem ticket40 : checked 28981000000 29093000000 550 2859524833 1245136571 0 = true := by decide +kernel
theorem ticket46 : checked 29577000000 29667000000 700 2874504912 1231091996 0 = true := by decide +kernel
theorem ticket52 : checked 30064000000 30140000000 800 2886848800 1219380334 0 = true := by decide +kernel
theorem ticket57 : checked 30438000000 30512000000 900 2896619533 1210246788 0 = true := by decide +kernel
theorem ticket62 : checked 30799000000 30869000000 900 2905927397 1201388339 0 = true := by decide +kernel

end Zolotarev.Seven.Tariff
