module

public import Proof.FamilyModels

@[expose] public section

namespace Zolotarev.Seven.Direct.Grid

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem band17_3 : treeFor test17 16 917504 5636096 55910400 60211200 = true := by decide +kernel

theorem band17_4 : treeFor test17 16 917504 5636096 60211200 62361600 = true := by decide +kernel

theorem band17_5 : treeFor test17 16 917504 5636096 62361600 64512000 = true := by decide +kernel

end Zolotarev.Seven.Direct.Grid
