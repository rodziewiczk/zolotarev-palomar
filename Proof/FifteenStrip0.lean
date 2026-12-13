module

public import Proof.FamilyModels

@[expose] public section

namespace Zolotarev.Seven.Direct.Grid

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem band15_0 : treeFor test15 14 917504 5636096 0 31129600 = true := by decide +kernel

theorem band15_1 : treeFor test15 14 917504 5636096 31129600 46694400 = true := by decide +kernel

theorem band15_2 : treeFor test15 13 917504 5636096 46694400 50585600 = true := by decide +kernel

theorem band15_3 : treeFor test15 15 917504 5636096 50585600 54476800 = true := by decide +kernel

theorem band15_4 : treeFor test15 15 917504 5636096 54476800 56422400 = true := by decide +kernel

end Zolotarev.Seven.Direct.Grid
