module

public import Proof.FifteenStrip0
public import Proof.FifteenStrip1
public import Proof.FifteenStrip2
public import Proof.SevenMeshCover

@[expose] public section

namespace Zolotarev.Seven.Direct.Grid

theorem cover15 : Covers test15 917504 5636096 0 124518400 := by
  have h0 := from_strip (by decide) (by decide) band15_0
  have h1 := from_strip (by decide) (by decide) band15_1
  have h2 := from_strip (by decide) (by decide) band15_2
  have h3 := from_strip (by decide) (by decide) band15_3
  have h4 := from_strip (by decide) (by decide) band15_4
  have h5 := from_strip (by decide) (by decide) band15_5
  have h6 := from_strip (by decide) (by decide) band15_6
  have h7 := from_strip (by decide) (by decide) band15_7
  have h8 := from_strip (by decide) (by decide) band15_8
  have h9 := from_strip (by decide) (by decide) band15_9
  have h10 := from_strip (by decide) (by decide) band15_10
  have h11 := from_strip (by decide) (by decide) band15_11
  have h12 := from_strip (by decide) (by decide) band15_12
  exact (join_t (join_t (join_t (join_t (join_t (join_t (join_t (join_t (join_t (join_t (join_t (join_t h0 h1) h2) h3) h4) h5) h6) h7) h8) h9) h10) h11) h12)

end Zolotarev.Seven.Direct.Grid
