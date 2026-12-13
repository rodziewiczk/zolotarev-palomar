module

public import Proof.Seven.Transform
public import Proof.Seven.Cell1

@[expose] public section

namespace Zolotarev.Seven
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem linked1 : allClose cell1 = true := by decide +kernel
end Zolotarev.Seven
