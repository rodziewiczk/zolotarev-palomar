module

public import Proof.FamilyModels

@[expose] public section

namespace Zolotarev.Seven.Direct.Grid

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem band11_9 : treeFor test11 11 917504 5636096 73728000 98304000 = true := by decide +kernel

end Zolotarev.Seven.Direct.Grid
