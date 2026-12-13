module

public import Proof.NineModels

@[expose] public section

namespace Zolotarev.Seven.Direct.Grid

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem band9M_0 : treeFor test9M 10 917504 5636096 0 21299200 = true := by decide +kernel

theorem band9M_1 : treeFor test9M 12 917504 5636096 21299200 31948800 = true := by decide +kernel

theorem band9M_2 : treeFor test9M 14 917504 5636096 31948800 37273600 = true := by decide +kernel

theorem band9M_3 : treeFor test9M 14 917504 5636096 37273600 38604800 = true := by decide +kernel

theorem band9M_4 : treeFor test9M 17 917504 5636096 38604800 39270400 = true := by decide +kernel

theorem band9M_5 : treeFor test9M 17 917504 5636096 39270400 39936000 = true := by decide +kernel

end Zolotarev.Seven.Direct.Grid
