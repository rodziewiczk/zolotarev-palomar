module

public import Proof.ShortModels

@[expose] public section

namespace Zolotarev.Seven.Direct.Grid

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem band4_0 : treeFor test4 7 917504 5636096 0 13107200 = true := by decide +kernel

theorem band4_1 : treeFor test4 8 917504 5636096 13107200 19660800 = true := by decide +kernel

theorem band4_2 : treeFor test4 9 917504 5636096 19660800 22937600 = true := by decide +kernel

theorem band4_3 : treeFor test4 16 917504 5636096 22937600 26214400 = true := by decide +kernel

theorem band4_4 : treeFor test4 14 917504 5636096 26214400 27033600 = true := by decide +kernel

theorem band4_5 : treeFor test4 13 917504 5636096 27033600 27852800 = true := by decide +kernel

theorem band4_6 : treeFor test4 14 917504 5636096 27852800 29491200 = true := by decide +kernel

theorem band4_7 : treeFor test4 13 917504 5636096 29491200 32768000 = true := by decide +kernel

theorem band4_8 : treeFor test4 10 917504 5636096 32768000 39321600 = true := by decide +kernel

theorem band4_9 : treeFor test4 8 917504 5636096 39321600 52428800 = true := by decide +kernel

end Zolotarev.Seven.Direct.Grid
