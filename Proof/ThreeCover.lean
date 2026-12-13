module

public import Proof.ThreeStrip0
public import Proof.SevenMeshCover

@[expose] public section

namespace Zolotarev.Seven.Direct.Grid

theorem cover3 : Covers test3 917504 5636096 0 45875200 := by
  have h0 := from_strip (by decide) (by decide) band3_0
  have h1 := from_strip (by decide) (by decide) band3_1
  have h2 := from_strip (by decide) (by decide) band3_2
  have h3 := from_strip (by decide) (by decide) band3_3
  have h4 := from_strip (by decide) (by decide) band3_4
  have h5 := from_strip (by decide) (by decide) band3_5
  exact (join_t (join_t (join_t (join_t (join_t h0 h1) h2) h3) h4) h5)

end Zolotarev.Seven.Direct.Grid
