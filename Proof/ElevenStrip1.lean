module

public import Proof.FamilyModels

@[expose] public section

namespace Zolotarev.Seven.Direct.Grid

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem band11_4 : treeFor test11 16 917504 5636096 46080000 49152000 = true := by decide +kernel

theorem band11_5 : treeFor test11 15 917504 5636096 49152000 52224000 = true := by decide +kernel

theorem band11_6 : treeFor test11 13 917504 5636096 52224000 55296000 = true := by decide +kernel

theorem band11_7 : treeFor test11 12 917504 5636096 55296000 61440000 = true := by decide +kernel

theorem band11_8 : treeFor test11 12 917504 5636096 61440000 73728000 = true := by decide +kernel

end Zolotarev.Seven.Direct.Grid
