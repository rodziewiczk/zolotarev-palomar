module

public import Proof.ArcFine

@[expose] public section

namespace Zolotarev.Arc

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem extra4_0 : cover refine4 22 2326528 2359296 26017792 29229056 = true := by
  decide +kernel

theorem extra4_1 : cover refine4 22 2359296 2392064 26017792 29229056 = true := by
  decide +kernel

end Zolotarev.Arc
