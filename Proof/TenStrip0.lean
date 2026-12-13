module

public import Proof.FamilyModels

@[expose] public section

namespace Zolotarev.Seven.Direct.Grid

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem band10_0 : treeFor test10 11 917504 5636096 0 22937600 = true := by decide +kernel

theorem band10_1 : treeFor test10 12 917504 5636096 22937600 34406400 = true := by decide +kernel

theorem band10_2 : treeFor test10 14 917504 5636096 34406400 40140800 = true := by decide +kernel

theorem band10_3 : treeFor test10 15 917504 5636096 40140800 43008000 = true := by decide +kernel

theorem band10_4 : treeFor test10 15 917504 5636096 43008000 45875200 = true := by decide +kernel

end Zolotarev.Seven.Direct.Grid
