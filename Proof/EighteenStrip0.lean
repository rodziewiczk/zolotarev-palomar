module

public import Proof.FamilyModels

@[expose] public section

namespace Zolotarev.Seven.Direct.Grid

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem band18_0 : treeFor test18 14 917504 5636096 0 36044800 = true := by decide +kernel

theorem band18_1 : treeFor test18 12 917504 5636096 36044800 45056000 = true := by decide +kernel

theorem band18_2 : treeFor test18 14 917504 5636096 45056000 54067200 = true := by decide +kernel

theorem band18_3 : treeFor test18 14 917504 5636096 54067200 58572800 = true := by decide +kernel

theorem band18_4 : treeFor test18 14 917504 5636096 58572800 60825600 = true := by decide +kernel

end Zolotarev.Seven.Direct.Grid
