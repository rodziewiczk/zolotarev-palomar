module

public import Proof.SevenPriceGrid

@[expose] public section

namespace Zolotarev.Twelve
open Seven.Tariff

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem ticket0 : checkedAt 9 20000000000 20813000000 100 2264881896 1036064438 900395209 = true := by decide +kernel
theorem ticket1 : checkedAt 9 20813000000 21496000000 100 2266017307 1040151378 899623934 = true := by decide +kernel
theorem ticket2 : checkedAt 9 21496000000 21560000000 75 2266017307 987338278 854808657 = true := by decide +kernel
theorem ticket3 : checkedAt 9 21560000000 22300000000 50 2429915954 1193429003 0 = true := by decide +kernel
theorem ticket4 : checkedAt 9 22300000000 23502000000 50 2575551293 1335618489 0 = true := by decide +kernel
theorem ticket5 : checkedAt 9 23502000000 24000000000 50 2575551293 1245026069 0 = true := by decide +kernel
theorem ticket6 : checkedAt 9 24000000000 25436000000 75 2653112182 1402375573 0 = true := by decide +kernel
theorem ticket7 : checkedAt 9 25436000000 26481000000 75 2662306846 1393962008 0 = true := by decide +kernel
theorem ticket8 : checkedAt 9 26481000000 27000000000 75 2662306846 1337880489 0 = true := by decide +kernel
theorem ticket9 : checkedAt 9 27000000000 27956000000 100 2708147701 1410736272 0 = true := by decide +kernel
theorem ticket10 : checkedAt 9 27956000000 28664000000 100 2717877621 1401698542 0 = true := by decide +kernel
theorem ticket11 : checkedAt 9 28664000000 29316000000 125 2726448037 1393771835 0 = true := by decide +kernel
theorem ticket12 : checkedAt 9 29316000000 29892000000 150 2734825950 1385782782 0 = true := by decide +kernel
theorem ticket13 : checkedAt 9 29892000000 30333000000 150 2742229452 1378752800 0 = true := by decide +kernel
theorem ticket14 : checkedAt 9 30333000000 30735000000 175 2748831150 1372764896 0 = true := by decide +kernel
theorem ticket15 : checkedAt 9 30735000000 31094000000 200 2754791611 1366961182 0 = true := by decide +kernel
theorem ticket16 : checkedAt 9 31094000000 31300000000 175 2754791611 1357944735 0 = true := by decide +kernel

end Zolotarev.Twelve
