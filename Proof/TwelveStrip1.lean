module

public import Proof.FamilyModels

@[expose] public section

namespace Zolotarev.Seven.Direct.Grid

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem band12_5 : treeFor test12 16 917504 5636096 49152000 50790400 = true := by decide +kernel

theorem band12_6 : treeFor test12 15 917504 5636096 50790400 52428800 = true := by decide +kernel

theorem band12_7 : treeFor test12 16 917504 5636096 52428800 55705600 = true := by decide +kernel

theorem band12_8 : treeFor test12 13 917504 5636096 55705600 58982400 = true := by decide +kernel

theorem band12_9 : treeFor test12 12 917504 5636096 58982400 65536000 = true := by decide +kernel

end Zolotarev.Seven.Direct.Grid
