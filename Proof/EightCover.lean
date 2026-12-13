module

public import Proof.EightStrip0
public import Proof.SevenMeshCover

@[expose] public section

namespace Zolotarev.Seven.Direct.Grid

theorem cover8 : Covers test8 917504 5636096 0 78643200 := by
  have h0 := from_strip (by decide) (by decide) band8_0
  have h1 := from_strip (by decide) (by decide) band8_1
  have h2 := from_strip (by decide) (by decide) band8_2
  have h3 := from_strip (by decide) (by decide) band8_3
  have h4 := from_strip (by decide) (by decide) band8_4
  have h5 := from_strip (by decide) (by decide) band8_5
  exact (join_t (join_t (join_t (join_t (join_t h0 h1) h2) h3) h4) h5)

end Zolotarev.Seven.Direct.Grid
