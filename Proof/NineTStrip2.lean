module

public import Proof.NineModels

@[expose] public section

namespace Zolotarev.Seven.Direct.Grid

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem band9T_10 : treeFor test9T 16 917504 5636096 43929600 45260800 = true := by decide +kernel

theorem band9T_11 : treeFor test9T 16 917504 5636096 45260800 47923200 = true := by decide +kernel

theorem band9T_12 : treeFor test9T 12 917504 5636096 47923200 53248000 = true := by decide +kernel

theorem band9T_13 : treeFor test9T 11 917504 5636096 53248000 63897600 = true := by decide +kernel

theorem band9T_14 : treeFor test9T 10 917504 5636096 63897600 85196800 = true := by decide +kernel

end Zolotarev.Seven.Direct.Grid
