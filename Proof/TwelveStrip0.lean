module

public import Proof.FamilyModels

@[expose] public section

namespace Zolotarev.Seven.Direct.Grid

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem band12_0 : treeFor test12 12 917504 5636096 0 26214400 = true := by decide +kernel

theorem band12_1 : treeFor test12 13 917504 5636096 26214400 39321600 = true := by decide +kernel

theorem band12_2 : treeFor test12 15 917504 5636096 39321600 45875200 = true := by decide +kernel

theorem band12_3 : treeFor test12 15 917504 5636096 45875200 47513600 = true := by decide +kernel

theorem band12_4 : treeFor test12 16 917504 5636096 47513600 49152000 = true := by decide +kernel

end Zolotarev.Seven.Direct.Grid
