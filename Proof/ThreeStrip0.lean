module

public import Proof.ShortModels

@[expose] public section

namespace Zolotarev.Seven.Direct.Grid

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem band3_0 : treeFor test3 13 917504 5636096 0 22937600 = true := by decide +kernel

theorem band3_1 : treeFor test3 13 917504 5636096 22937600 24371200 = true := by decide +kernel

theorem band3_2 : treeFor test3 13 917504 5636096 24371200 25804800 = true := by decide +kernel

theorem band3_3 : treeFor test3 13 917504 5636096 25804800 28672000 = true := by decide +kernel

theorem band3_4 : treeFor test3 10 917504 5636096 28672000 34406400 = true := by decide +kernel

theorem band3_5 : treeFor test3 8 917504 5636096 34406400 45875200 = true := by decide +kernel

end Zolotarev.Seven.Direct.Grid
