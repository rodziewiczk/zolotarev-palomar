module

public import Proof.SevenPriceGrid

@[expose] public section

namespace Zolotarev.Sixteen
open Seven.Tariff

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem ticket0 : checkedAt 13 20000000000 20914000000 100 2256717053 1029077733 906476045 = true := by decide +kernel
theorem ticket1 : checkedAt 13 20914000000 21515000000 75 2257268145 1031172533 906314477 = true := by decide +kernel
theorem ticket2 : checkedAt 13 21515000000 21560000000 50 2257268145 1023965065 903075629 = true := by decide +kernel
theorem ticket3 : checkedAt 13 21560000000 22300000000 50 2371618093 1147567617 0 = true := by decide +kernel
theorem ticket4 : checkedAt 13 22300000000 23935000000 50 2560289257 1349832861 0 = true := by decide +kernel
theorem ticket5 : checkedAt 13 23935000000 24000000000 50 2560289257 1103120509 0 = true := by decide +kernel
theorem ticket6 : checkedAt 13 24000000000 25647000000 50 2632868917 1421682769 0 = true := by decide +kernel
theorem ticket7 : checkedAt 13 25647000000 26915000000 50 2637562701 1417311145 0 = true := by decide +kernel
theorem ticket8 : checkedAt 13 26915000000 27000000000 50 2637562701 1242189429 0 = true := by decide +kernel
theorem ticket9 : checkedAt 13 27000000000 28505000000 75 2672077573 1444822137 0 = true := by decide +kernel
theorem ticket10 : checkedAt 13 28505000000 29625000000 75 2680960077 1436254981 0 = true := by decide +kernel
theorem ticket11 : checkedAt 13 29625000000 30679000000 100 2689008521 1428811613 0 = true := by decide +kernel
theorem ticket12 : checkedAt 13 30679000000 31241000000 75 2697601121 1420932801 0 = true := by decide +kernel
theorem ticket13 : checkedAt 13 31241000000 31300000000 75 2697601121 1355447849 0 = true := by decide +kernel

end Zolotarev.Sixteen
