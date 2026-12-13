module

public import Proof.FamilyModels

@[expose] public section

namespace Zolotarev.Seven.Direct.Grid

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem band16_7 : treeFor test16 16 917504 5636096 63488000 65536000 = true := by decide +kernel

theorem band16_8 : treeFor test16 16 917504 5636096 65536000 69632000 = true := by decide +kernel

theorem band16_9 : treeFor test16 13 917504 5636096 69632000 73728000 = true := by decide +kernel

theorem band16_10 : treeFor test16 13 917504 5636096 73728000 81920000 = true := by decide +kernel

end Zolotarev.Seven.Direct.Grid
