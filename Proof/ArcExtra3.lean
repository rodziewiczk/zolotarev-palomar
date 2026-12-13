module

public import Proof.ArcFine

@[expose] public section

namespace Zolotarev.Arc

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem extra3_0 : cover refine3 22 2686976 2818048 25100288 28508160 = true := by
  decide +kernel

theorem extra3_1 : cover refine3 22 2818048 2949120 25100288 28508160 = true := by
  decide +kernel

end Zolotarev.Arc
