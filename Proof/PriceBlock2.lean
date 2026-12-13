module

public import Proof.SevenPriceGrid

@[expose] public section

/-! Numeric subintervals for the scalar Fourier comparison. -/

namespace Zolotarev.Seven.Tariff

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem ticket0 : checked 20000000000 20294000000 150 2220550493 967597215 819748040 = true := by decide +kernel
theorem ticket2 : checked 20572000000 20804000000 250 2224348229 969114038 817067271 = true := by decide +kernel
theorem ticket8 : checked 21400000000 21463000000 750 2228907807 968437821 813719834 = true := by decide +kernel
theorem ticket17 : checked 24438000000 24856000000 125 2716422571 1299644031 0 = true := by decide +kernel
theorem ticket35 : checked 28346000000 28484000000 400 2843803137 1259769418 0 = true := by decide +kernel
theorem ticket38 : checked 28745000000 28869000000 500 2853762581 1250620056 0 = true := by decide +kernel
theorem ticket49 : checked 29831000000 29907000000 700 2880879333 1225169273 0 = true := by decide +kernel
theorem ticket65 : checked 31011000000 31083000000 900 2911657926 1196231221 0 = true := by decide +kernel
theorem ticket66 : checked 31083000000 31147000000 800 2913387365 1194606258 0 = true := by decide +kernel

end Zolotarev.Seven.Tariff
