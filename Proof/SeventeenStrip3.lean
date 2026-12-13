module

public import Proof.FamilyModels

@[expose] public section

namespace Zolotarev.Seven.Direct.Grid

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem band17_10 : treeFor test17 13 917504 5636096 77414400 86016000 = true := by decide +kernel

theorem band17_11 : treeFor test17 13 917504 5636096 86016000 103219200 = true := by decide +kernel

theorem band17_12 : treeFor test17 12 917504 5636096 103219200 137625600 = true := by decide +kernel

end Zolotarev.Seven.Direct.Grid
