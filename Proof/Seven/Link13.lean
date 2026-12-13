module

public import Proof.Seven.Transform
public import Proof.Seven.Cell13

@[expose] public section

namespace Zolotarev.Seven
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem linked13 : allClose cell13 = true := by decide +kernel
end Zolotarev.Seven
