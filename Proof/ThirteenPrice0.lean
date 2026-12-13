module

public import Proof.SevenPriceGrid

@[expose] public section

namespace Zolotarev.Thirteen
open Seven.Tariff

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem ticket0 : checkedAt 10 20000000000 20848000000 100 2262371802 1034553473 902420453 = true := by decide +kernel
theorem ticket1 : checkedAt 10 20848000000 21560000000 100 2262371802 1035596750 898729847 = true := by decide +kernel
theorem ticket2 : checkedAt 10 21560000000 22300000000 50 2408955817 1177862890 0 = true := by decide +kernel
theorem ticket3 : checkedAt 10 22300000000 23631000000 50 2570224312 1340394068 0 = true := by decide +kernel
theorem ticket4 : checkedAt 10 23631000000 24000000000 50 2570224312 1200013912 0 = true := by decide +kernel
theorem ticket5 : checkedAt 10 24000000000 25224000000 50 2647987890 1407386908 0 = true := by decide +kernel
theorem ticket6 : checkedAt 10 25224000000 26517000000 75 2651643652 1403729271 0 = true := by decide +kernel
theorem ticket7 : checkedAt 10 26517000000 27000000000 50 2651643652 1382447912 0 = true := by decide +kernel
theorem ticket8 : checkedAt 10 27000000000 27956000000 75 2696301372 1421786723 0 = true := by decide +kernel
theorem ticket9 : checkedAt 10 27956000000 28865000000 100 2704864023 1413907883 0 = true := by decide +kernel
theorem ticket10 : checkedAt 10 28865000000 29541000000 100 2713840133 1405470111 0 = true := by decide +kernel
theorem ticket11 : checkedAt 10 29541000000 30175000000 125 2721806364 1398131646 0 = true := by decide +kernel
theorem ticket12 : checkedAt 10 30175000000 30741000000 150 2729649372 1390619808 0 = true := by decide +kernel
theorem ticket13 : checkedAt 10 30741000000 31175000000 150 2736703752 1384034474 0 = true := by decide +kernel
theorem ticket14 : checkedAt 10 31175000000 31292000000 100 2740691387 1380364838 0 = true := by decide +kernel
theorem ticket15 : checkedAt 10 31292000000 31300000000 100 2740691387 1366178926 0 = true := by decide +kernel

end Zolotarev.Thirteen
