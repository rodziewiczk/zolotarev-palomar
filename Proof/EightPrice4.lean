module

public import Proof.SevenPriceGrid

@[expose] public section

namespace Zolotarev.Eight
open Seven.Tariff

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem ticket0 : checkedAt 5 20000000000 20549000000 100 2285704656 1034876061 885230654 = true := by decide +kernel
theorem ticket5 : checkedAt 5 21560000000 22300000000 50 2610171507 1301342121 0 = true := by decide +kernel
theorem ticket9 : checkedAt 5 24000000000 24764000000 100 2710257018 1349013942 0 = true := by decide +kernel
theorem ticket14 : checkedAt 5 26666000000 26967000000 175 2748967240 1312560237 0 = true := by decide +kernel
theorem ticket20 : checkedAt 5 28281000000 28515000000 250 2816695214 1308960108 0 = true := by decide +kernel
theorem ticket25 : checkedAt 5 29299000000 29467000000 400 2839136950 1287909703 0 = true := by decide +kernel
theorem ticket30 : checkedAt 5 30023000000 30145000000 550 2855561437 1272257031 0 = true := by decide +kernel
theorem ticket35 : checkedAt 5 30565000000 30660000000 700 2868375618 1260320520 0 = true := by decide +kernel
theorem ticket40 : checkedAt 5 30992000000 31073000000 875 2878664545 1250671030 0 = true := by decide +kernel

end Zolotarev.Eight
