module

public import Proof.FamilyModels

@[expose] public section

namespace Zolotarev.Seven.Direct.Grid

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem band8_0 : treeFor test8 9 917504 5636096 0 19660800 = true := by decide +kernel

theorem band8_1 : treeFor test8 11 917504 5636096 19660800 29491200 = true := by decide +kernel

theorem band8_2 : treeFor test8 16 917504 5636096 29491200 39321600 = true := by decide +kernel

theorem band8_3 : treeFor test8 16 917504 5636096 39321600 49152000 = true := by decide +kernel

theorem band8_4 : treeFor test8 11 917504 5636096 49152000 58982400 = true := by decide +kernel

theorem band8_5 : treeFor test8 10 917504 5636096 58982400 78643200 = true := by decide +kernel

end Zolotarev.Seven.Direct.Grid
