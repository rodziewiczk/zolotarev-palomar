module

public import Proof.FamilyModels

@[expose] public section

namespace Zolotarev.Seven.Direct.Grid

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem band16_11 : treeFor test16 13 917504 5636096 81920000 98304000 = true := by decide +kernel

theorem band16_12 : treeFor test16 12 917504 5636096 98304000 131072000 = true := by decide +kernel

end Zolotarev.Seven.Direct.Grid
