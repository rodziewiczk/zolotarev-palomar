module

public import Proof.FamilyModels

@[expose] public section

namespace Zolotarev.Seven.Direct.Grid

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem band15_9 : treeFor test15 13 917504 5636096 66150400 70041600 = true := by decide +kernel

theorem band15_10 : treeFor test15 13 917504 5636096 70041600 77824000 = true := by decide +kernel

theorem band15_11 : treeFor test15 13 917504 5636096 77824000 93388800 = true := by decide +kernel

theorem band15_12 : treeFor test15 12 917504 5636096 93388800 124518400 = true := by decide +kernel

end Zolotarev.Seven.Direct.Grid
