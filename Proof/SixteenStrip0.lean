module

public import Proof.FamilyModels

@[expose] public section

namespace Zolotarev.Seven.Direct.Grid

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem band16_0 : treeFor test16 14 917504 5636096 0 32768000 = true := by decide +kernel

theorem band16_1 : treeFor test16 15 917504 5636096 32768000 49152000 = true := by decide +kernel

theorem band16_2 : treeFor test16 13 917504 5636096 49152000 53248000 = true := by decide +kernel

theorem band16_3 : treeFor test16 16 917504 5636096 53248000 57344000 = true := by decide +kernel

end Zolotarev.Seven.Direct.Grid
