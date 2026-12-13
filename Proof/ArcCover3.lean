module

public import Proof.ArcBoxes

@[expose] public section

namespace Zolotarev.Arc

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem cover3 : cover box3 20 2129920 3112960 22609920 29163520 = true := by
  decide +kernel

end Zolotarev.Arc
