module

public import Proof.NineModels

@[expose] public section

namespace Zolotarev.Seven.Direct.Grid

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem band9M_6 : treeFor test9M 20 917504 5636096 39936000 41267200 = true := by decide +kernel

theorem band9M_7 : treeFor test9M 17 917504 5636096 41267200 41932800 = true := by decide +kernel

theorem band9M_8 : treeFor test9M 17 917504 5636096 41932800 42598400 = true := by decide +kernel

end Zolotarev.Seven.Direct.Grid
