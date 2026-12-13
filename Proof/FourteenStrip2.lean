module

public import Proof.FamilyModels

@[expose] public section

namespace Zolotarev.Seven.Direct.Grid

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem band14_7 : treeFor test14 17 917504 5636096 55296000 55756800 = true := by decide +kernel

theorem band14_8 : treeFor test14 17 917504 5636096 55756800 56217600 = true := by decide +kernel

theorem band14_9 : treeFor test14 17 917504 5636096 56217600 57139200 = true := by decide +kernel

end Zolotarev.Seven.Direct.Grid
