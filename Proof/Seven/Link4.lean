module

public import Proof.Seven.Transform
public import Proof.Seven.Cell4

@[expose] public section

namespace Zolotarev.Seven
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem linked4 : allClose cell4 = true := by decide +kernel
end Zolotarev.Seven
