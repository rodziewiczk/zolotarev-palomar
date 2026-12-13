module

public import Proof.FamilyModels

@[expose] public section

namespace Zolotarev.Seven.Direct.Grid

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem band14_0 : treeFor test14 14 917504 5636096 0 29491200 = true := by decide +kernel

theorem band14_1 : treeFor test14 14 917504 5636096 29491200 44236800 = true := by decide +kernel

theorem band14_2 : treeFor test14 13 917504 5636096 44236800 47923200 = true := by decide +kernel

theorem band14_3 : treeFor test14 16 917504 5636096 47923200 51609600 = true := by decide +kernel

end Zolotarev.Seven.Direct.Grid
