module

public import Proof.SevenMesh

@[expose] public section

/-! A closed threshold strip for the six-summand comparison. -/

namespace Zolotarev.Seven.Direct.Grid

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem sixStrip3 : treeFor sixTests 18 917504 5636096 32614400 33280000 = true := by decide +kernel

end Zolotarev.Seven.Direct.Grid
