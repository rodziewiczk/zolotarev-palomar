module

public import Proof.FamilyModels

@[expose] public section

namespace Zolotarev.Seven.Direct.Grid

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem band13_8 : treeFor test13 12 917504 5636096 69632000 83558400 = true := by decide +kernel

theorem band13_9 : treeFor test13 11 917504 5636096 83558400 111411200 = true := by decide +kernel

end Zolotarev.Seven.Direct.Grid
