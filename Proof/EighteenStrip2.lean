module

public import Proof.FamilyModels

@[expose] public section

namespace Zolotarev.Seven.Direct.Grid

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem band18_8 : treeFor test18 16 917504 5636096 67584000 69836800 = true := by decide +kernel

theorem band18_9 : treeFor test18 15 917504 5636096 69836800 72089600 = true := by decide +kernel

theorem band18_10 : treeFor test18 15 917504 5636096 72089600 76595200 = true := by decide +kernel

end Zolotarev.Seven.Direct.Grid
