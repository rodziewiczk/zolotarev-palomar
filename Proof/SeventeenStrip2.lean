module

public import Proof.FamilyModels

@[expose] public section

namespace Zolotarev.Seven.Direct.Grid

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem band17_6 : treeFor test17 16 917504 5636096 64512000 66662400 = true := by decide +kernel

theorem band17_7 : treeFor test17 15 917504 5636096 66662400 68812800 = true := by decide +kernel

theorem band17_8 : treeFor test17 15 917504 5636096 68812800 73113600 = true := by decide +kernel

theorem band17_9 : treeFor test17 13 917504 5636096 73113600 77414400 = true := by decide +kernel

end Zolotarev.Seven.Direct.Grid
