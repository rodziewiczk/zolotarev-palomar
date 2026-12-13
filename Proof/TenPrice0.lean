module

public import Proof.SevenPriceGrid

@[expose] public section

namespace Zolotarev.Ten
open Seven.Tariff

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem ticket1 : checkedAt 7 20714000000 21385000000 125 2274334918 1042616246 893615848 = true := by decide +kernel
theorem ticket3 : checkedAt 7 21560000000 22300000000 50 2495039370 1237037481 0 = true := by decide +kernel
theorem ticket4 : checkedAt 7 22300000000 23542000000 75 2588047133 1323824168 0 = true := by decide +kernel
theorem ticket7 : checkedAt 7 25039000000 25782000000 75 2683763355 1373632555 0 = true := by decide +kernel
theorem ticket9 : checkedAt 7 26502000000 27000000000 100 2692497360 1353822606 0 = true := by decide +kernel
theorem ticket11 : checkedAt 7 27653000000 28146000000 125 2749197448 1372056153 0 = true := by decide +kernel
theorem ticket13 : checkedAt 7 28602000000 29011000000 175 2764301134 1357979435 0 = true := by decide +kernel
theorem ticket15 : checkedAt 7 29375000000 29697000000 225 2777481428 1345722618 0 = true := by decide +kernel
theorem ticket17 : checkedAt 7 29982000000 30235000000 275 2788375845 1335597441 0 = true := by decide +kernel
theorem ticket19 : checkedAt 7 30460000000 30660000000 325 2797097381 1327199067 0 = true := by decide +kernel
theorem ticket21 : checkedAt 7 30851000000 31021000000 400 2804792091 1320154477 0 = true := by decide +kernel
theorem ticket23 : checkedAt 7 31180000000 31297000000 400 2810908205 1314434126 0 = true := by decide +kernel

end Zolotarev.Ten
