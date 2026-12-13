module

public import Proof.FamilyModels

@[expose] public section

namespace Zolotarev.Seven.Direct.Grid

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem band12_10 : treeFor test12 12 917504 5636096 65536000 78643200 = true := by decide +kernel

theorem band12_11 : treeFor test12 11 917504 5636096 78643200 104857600 = true := by decide +kernel

end Zolotarev.Seven.Direct.Grid
