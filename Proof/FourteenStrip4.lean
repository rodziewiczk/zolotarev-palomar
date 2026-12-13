module

public import Proof.FamilyModels

@[expose] public section

namespace Zolotarev.Seven.Direct.Grid

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem band14_14 : treeFor test14 13 917504 5636096 66355200 73728000 = true := by decide +kernel

theorem band14_15 : treeFor test14 12 917504 5636096 73728000 88473600 = true := by decide +kernel

theorem band14_16 : treeFor test14 12 917504 5636096 88473600 117964800 = true := by decide +kernel

end Zolotarev.Seven.Direct.Grid
