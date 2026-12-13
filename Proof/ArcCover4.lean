module

public import Proof.ArcBoxes

@[expose] public section

namespace Zolotarev.Arc

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem cover4_0 : cover box4 20 2031616 2293760 23920640 32768000 = true := by
  decide +kernel

theorem cover4_1 : cover box4 20 2293760 2326528 23920640 32768000 = true := by
  decide +kernel

theorem cover4_2 : cover box4 20 2326528 2359296 23920640 32768000 = true := by
  decide +kernel

theorem cover4_3 : cover box4 20 2359296 2392064 23920640 32768000 = true := by
  decide +kernel

theorem cover4_4 : cover box4 20 2392064 2457600 23920640 32768000 = true := by
  decide +kernel

theorem cover4_5 : cover box4 20 2457600 2555904 23920640 32768000 = true := by
  decide +kernel

theorem cover4_6 : cover box4 20 2555904 2686976 23920640 32768000 = true := by
  decide +kernel

theorem cover4_7 : cover box4 20 2686976 2916352 23920640 32768000 = true := by
  decide +kernel

theorem cover4_8 : cover box4 20 2916352 3244032 23920640 32768000 = true := by
  decide +kernel

end Zolotarev.Arc
