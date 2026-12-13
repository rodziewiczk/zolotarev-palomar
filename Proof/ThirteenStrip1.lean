module

public import Proof.FamilyModels

@[expose] public section

namespace Zolotarev.Seven.Direct.Grid

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem band13_4 : treeFor test13 15 917504 5636096 52224000 55705600 = true := by decide +kernel

theorem band13_5 : treeFor test13 15 917504 5636096 55705600 59187200 = true := by decide +kernel

theorem band13_6 : treeFor test13 13 917504 5636096 59187200 62668800 = true := by decide +kernel

theorem band13_7 : treeFor test13 12 917504 5636096 62668800 69632000 = true := by decide +kernel

end Zolotarev.Seven.Direct.Grid
