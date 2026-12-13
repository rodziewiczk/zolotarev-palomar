module

public import Proof.NineModels

@[expose] public section

namespace Zolotarev.Seven.Direct.Grid

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem band9T_6 : treeFor test9T 19 917504 5636096 40601600 41267200 = true := by decide +kernel

theorem band9T_7 : treeFor test9T 17 917504 5636096 41267200 41932800 = true := by decide +kernel

theorem band9T_8 : treeFor test9T 17 917504 5636096 41932800 42598400 = true := by decide +kernel

theorem band9T_9 : treeFor test9T 16 917504 5636096 42598400 43929600 = true := by decide +kernel

end Zolotarev.Seven.Direct.Grid
