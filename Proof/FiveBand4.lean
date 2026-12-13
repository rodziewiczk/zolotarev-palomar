module

public import Proof.SevenMesh

@[expose] public section

/-! A closed threshold strip for the five-summand comparison. -/

namespace Zolotarev.Seven.Direct.Grid

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem fiveStrip4 : treeFor fiveTests 18 917504 5636096 31616000 31948800 = true := by decide +kernel

end Zolotarev.Seven.Direct.Grid
