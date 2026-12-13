module

public import Proof.SevenPriceGrid

@[expose] public section

/-! Numeric subintervals for the scalar Fourier comparison. -/

namespace Zolotarev.Seven.Tariff

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem ticket1 : checked 20294000000 20572000000 200 2222516173 968728189 818209403 = true := by decide +kernel
theorem ticket7 : checked 21326000000 21400000000 600 2228409199 968430330 813996860 = true := by decide +kernel
theorem ticket9 : checked 21463000000 21513000000 900 2229150298 968257253 813401428 = true := by decide +kernel
theorem ticket11 : checked 21560000000 22300000000 100 2549430052 1222786044 0 = true := by decide +kernel
theorem ticket22 : checked 26042000000 26273000000 250 2744566787 1273245207 0 = true := by decide +kernel
theorem ticket26 : checked 26799000000 26934000000 350 2759535404 1259213919 0 = true := by decide +kernel
theorem ticket39 : checked 28869000000 28981000000 500 2856718587 1247876165 0 = true := by decide +kernel
theorem ticket42 : checked 29195000000 29298000000 600 2864892053 1240156654 0 = true := by decide +kernel
theorem ticket67 : checked 31147000000 31221000000 900 2915256170 1192848614 0 = true := by decide +kernel

end Zolotarev.Seven.Tariff
