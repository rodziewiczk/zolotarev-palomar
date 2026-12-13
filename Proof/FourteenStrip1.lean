module

public import Proof.FamilyModels

@[expose] public section

namespace Zolotarev.Seven.Direct.Grid

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem band14_4 : treeFor test14 17 917504 5636096 51609600 53452800 = true := by decide +kernel

theorem band14_5 : treeFor test14 17 917504 5636096 53452800 54374400 = true := by decide +kernel

theorem band14_6 : treeFor test14 17 917504 5636096 54374400 55296000 = true := by decide +kernel

end Zolotarev.Seven.Direct.Grid
