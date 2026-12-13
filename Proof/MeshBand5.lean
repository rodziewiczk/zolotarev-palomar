module

public import Proof.SevenMesh

@[expose] public section

/-! Kernel verification of a threshold interval, including both endpoints. -/

namespace Zolotarev.Seven.Direct.Grid

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem strip5 : tree 18 917504 5636096 38604800 39936000 = true := by decide +kernel

end Zolotarev.Seven.Direct.Grid
