module

public import Proof.FamilyModels

@[expose] public section

namespace Zolotarev.Seven.Direct.Grid

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem band18_5 : treeFor test18 15 917504 5636096 60825600 63078400 = true := by decide +kernel

theorem band18_6 : treeFor test18 16 917504 5636096 63078400 65331200 = true := by decide +kernel

theorem band18_7 : treeFor test18 16 917504 5636096 65331200 67584000 = true := by decide +kernel

end Zolotarev.Seven.Direct.Grid
