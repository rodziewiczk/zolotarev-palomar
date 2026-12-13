module

public import Proof.FamilyModels

@[expose] public section

namespace Zolotarev.Seven.Direct.Grid

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem band10_5 : treeFor test10 16 917504 5636096 45875200 51609600 = true := by decide +kernel

theorem band10_6 : treeFor test10 12 917504 5636096 51609600 57344000 = true := by decide +kernel

theorem band10_7 : treeFor test10 11 917504 5636096 57344000 68812800 = true := by decide +kernel

theorem band10_8 : treeFor test10 11 917504 5636096 68812800 91750400 = true := by decide +kernel

end Zolotarev.Seven.Direct.Grid
