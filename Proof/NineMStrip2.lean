module

public import Proof.NineModels

@[expose] public section

namespace Zolotarev.Seven.Direct.Grid

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem band9M_9 : treeFor test9M 17 917504 5636096 42598400 45260800 = true := by decide +kernel

theorem band9M_10 : treeFor test9M 16 917504 5636096 45260800 47923200 = true := by decide +kernel

theorem band9M_11 : treeFor test9M 12 917504 5636096 47923200 53248000 = true := by decide +kernel

theorem band9M_12 : treeFor test9M 11 917504 5636096 53248000 63897600 = true := by decide +kernel

theorem band9M_13 : treeFor test9M 10 917504 5636096 63897600 85196800 = true := by decide +kernel

end Zolotarev.Seven.Direct.Grid
