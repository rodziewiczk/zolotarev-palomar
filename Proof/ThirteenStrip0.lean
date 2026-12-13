module

public import Proof.FamilyModels

@[expose] public section

namespace Zolotarev.Seven.Direct.Grid

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem band13_0 : treeFor test13 13 917504 5636096 0 27852800 = true := by decide +kernel

theorem band13_1 : treeFor test13 13 917504 5636096 27852800 41779200 = true := by decide +kernel

theorem band13_2 : treeFor test13 15 917504 5636096 41779200 48742400 = true := by decide +kernel

theorem band13_3 : treeFor test13 15 917504 5636096 48742400 52224000 = true := by decide +kernel

end Zolotarev.Seven.Direct.Grid
