module

public import Proof.SevenPriceGrid

@[expose] public section

namespace Zolotarev.Eight
open Seven.Tariff

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem ticket1 : checkedAt 5 20549000000 21039000000 125 2288370599 1036705029 883275778 = true := by decide +kernel
theorem ticket8 : checkedAt 5 23868000000 24000000000 75 2621166494 1240370789 0 = true := by decide +kernel
theorem ticket13 : checkedAt 5 26274000000 26666000000 175 2742702042 1318441230 0 = true := by decide +kernel
theorem ticket18 : checkedAt 5 27721000000 28029000000 225 2805446890 1319472319 0 = true := by decide +kernel
theorem ticket23 : checkedAt 5 28931000000 29116000000 325 2830738522 1295716973 0 = true := by decide +kernel
theorem ticket28 : checkedAt 5 29757000000 29898000000 500 2849585186 1278066440 0 = true := by decide +kernel
theorem ticket33 : checkedAt 5 30363000000 30469000000 650 2863630431 1264795448 0 = true := by decide +kernel
theorem ticket38 : checkedAt 5 30833000000 30913000000 750 2874715464 1254380224 0 = true := by decide +kernel
theorem ticket43 : checkedAt 5 31226000000 31298000000 950 2884223346 1245318746 0 = true := by decide +kernel

end Zolotarev.Eight
