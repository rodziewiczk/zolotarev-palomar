module

public import Proof.FamilyModels

@[expose] public section

namespace Zolotarev.Seven.Direct.Grid

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem band16_4 : treeFor test16 16 917504 5636096 57344000 59392000 = true := by decide +kernel

theorem band16_5 : treeFor test16 17 917504 5636096 59392000 61440000 = true := by decide +kernel

theorem band16_6 : treeFor test16 16 917504 5636096 61440000 63488000 = true := by decide +kernel

end Zolotarev.Seven.Direct.Grid
