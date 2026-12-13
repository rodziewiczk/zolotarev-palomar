module

public import Proof.FamilyModels

@[expose] public section

namespace Zolotarev.Seven.Direct.Grid

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem band15_5 : treeFor test15 15 917504 5636096 56422400 58368000 = true := by decide +kernel

theorem band15_6 : treeFor test15 15 917504 5636096 58368000 60313600 = true := by decide +kernel

theorem band15_7 : treeFor test15 14 917504 5636096 60313600 62259200 = true := by decide +kernel

theorem band15_8 : treeFor test15 15 917504 5636096 62259200 66150400 = true := by decide +kernel

end Zolotarev.Seven.Direct.Grid
