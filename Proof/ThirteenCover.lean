module

public import Proof.ThirteenStrip0
public import Proof.ThirteenStrip1
public import Proof.ThirteenStrip2
public import Proof.SevenMeshCover

@[expose] public section

namespace Zolotarev.Seven.Direct.Grid

theorem cover13 : Covers test13 917504 5636096 0 111411200 := by
  have h0 := from_strip (by decide) (by decide) band13_0
  have h1 := from_strip (by decide) (by decide) band13_1
  have h2 := from_strip (by decide) (by decide) band13_2
  have h3 := from_strip (by decide) (by decide) band13_3
  have h4 := from_strip (by decide) (by decide) band13_4
  have h5 := from_strip (by decide) (by decide) band13_5
  have h6 := from_strip (by decide) (by decide) band13_6
  have h7 := from_strip (by decide) (by decide) band13_7
  have h8 := from_strip (by decide) (by decide) band13_8
  have h9 := from_strip (by decide) (by decide) band13_9
  exact (join_t (join_t (join_t (join_t (join_t (join_t (join_t (join_t (join_t h0 h1) h2) h3) h4) h5) h6) h7) h8) h9)

end Zolotarev.Seven.Direct.Grid
