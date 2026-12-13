module

public import Proof.FamilyModels

@[expose] public section

namespace Zolotarev.Seven.Direct.Grid

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem band17_0 : treeFor test17 14 917504 5636096 0 34406400 = true := by decide +kernel

theorem band17_1 : treeFor test17 15 917504 5636096 34406400 51609600 = true := by decide +kernel

theorem band17_2 : treeFor test17 14 917504 5636096 51609600 55910400 = true := by decide +kernel

end Zolotarev.Seven.Direct.Grid
