module

public import Proof.FamilyModels

@[expose] public section

namespace Zolotarev.Seven.Direct.Grid

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem band11_0 : treeFor test11 12 917504 5636096 0 24576000 = true := by decide +kernel

theorem band11_1 : treeFor test11 13 917504 5636096 24576000 36864000 = true := by decide +kernel

theorem band11_2 : treeFor test11 14 917504 5636096 36864000 43008000 = true := by decide +kernel

theorem band11_3 : treeFor test11 15 917504 5636096 43008000 46080000 = true := by decide +kernel

end Zolotarev.Seven.Direct.Grid
