module

public import Proof.SevenMesh

@[expose] public section

/-! A closed threshold strip for the six-summand comparison. -/

namespace Zolotarev.Seven.Direct.Grid

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem sixStrip5 : treeFor sixTests 18 917504 5636096 33945600 34611200 = true := by decide +kernel

end Zolotarev.Seven.Direct.Grid
