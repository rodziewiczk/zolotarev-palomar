module

public import Proof.SevenPriceGrid

@[expose] public section

namespace Zolotarev.Eight
open Seven.Tariff

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem ticket2 : checkedAt 5 21039000000 21442000000 150 2290555576 1037126128 881594239 = true := by decide +kernel
theorem ticket10 : checkedAt 5 24764000000 25315000000 100 2719210735 1340355736 0 = true := by decide +kernel
theorem ticket15 : checkedAt 5 26967000000 27000000000 125 2748967240 1296796154 0 = true := by decide +kernel
theorem ticket19 : checkedAt 5 28029000000 28281000000 225 2811335141 1313945162 0 = true := by decide +kernel
theorem ticket24 : checkedAt 5 29116000000 29299000000 375 2835073923 1291719733 0 = true := by decide +kernel
theorem ticket29 : checkedAt 5 29898000000 30023000000 500 2852695938 1275129791 0 = true := by decide +kernel
theorem ticket34 : checkedAt 5 30469000000 30565000000 650 2865966550 1262465099 0 = true := by decide +kernel
theorem ticket39 : checkedAt 5 30913000000 30992000000 800 2876577966 1252470727 0 = true := by decide +kernel
theorem ticket44 : checkedAt 5 31298000000 31300000000 500 2884223346 1244202307 0 = true := by decide +kernel

end Zolotarev.Eight
