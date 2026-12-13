module

public import Proof.FamilyModels

@[expose] public section

namespace Zolotarev.Seven.Direct.Grid

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem band14_10 : treeFor test14 17 917504 5636096 57139200 58982400 = true := by decide +kernel

theorem band14_11 : treeFor test14 18 917504 5636096 58982400 60825600 = true := by decide +kernel

theorem band14_12 : treeFor test14 14 917504 5636096 60825600 62668800 = true := by decide +kernel

theorem band14_13 : treeFor test14 13 917504 5636096 62668800 66355200 = true := by decide +kernel

end Zolotarev.Seven.Direct.Grid
