module

public import Proof.NineModels

@[expose] public section

namespace Zolotarev.Seven.Direct.Grid

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem band9T_0 : treeFor test9T 10 917504 5636096 0 21299200 = true := by decide +kernel

theorem band9T_1 : treeFor test9T 12 917504 5636096 21299200 31948800 = true := by decide +kernel

theorem band9T_2 : treeFor test9T 14 917504 5636096 31948800 37273600 = true := by decide +kernel

theorem band9T_3 : treeFor test9T 14 917504 5636096 37273600 38604800 = true := by decide +kernel

theorem band9T_4 : treeFor test9T 18 917504 5636096 38604800 39936000 = true := by decide +kernel

theorem band9T_5 : treeFor test9T 18 917504 5636096 39936000 40601600 = true := by decide +kernel

end Zolotarev.Seven.Direct.Grid
