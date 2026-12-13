module

public import Proof.FamilyModels

@[expose] public section

namespace Zolotarev.Seven.Direct.Grid

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem band18_11 : treeFor test18 13 917504 5636096 76595200 81100800 = true := by decide +kernel

theorem band18_12 : treeFor test18 13 917504 5636096 81100800 90112000 = true := by decide +kernel

theorem band18_13 : treeFor test18 13 917504 5636096 90112000 108134400 = true := by decide +kernel

theorem band18_14 : treeFor test18 12 917504 5636096 108134400 144179200 = true := by decide +kernel

end Zolotarev.Seven.Direct.Grid
