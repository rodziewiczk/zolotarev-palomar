module

public import Proof.EighteenStrip0
public import Proof.EighteenStrip1
public import Proof.EighteenStrip2
public import Proof.EighteenStrip3
public import Proof.SevenMeshCover

@[expose] public section

namespace Zolotarev.Seven.Direct.Grid

theorem cover18 : Covers test18 917504 5636096 0 144179200 := by
  have h0 := from_strip (by decide) (by decide) band18_0
  have h1 := from_strip (by decide) (by decide) band18_1
  have h2 := from_strip (by decide) (by decide) band18_2
  have h3 := from_strip (by decide) (by decide) band18_3
  have h4 := from_strip (by decide) (by decide) band18_4
  have h5 := from_strip (by decide) (by decide) band18_5
  have h6 := from_strip (by decide) (by decide) band18_6
  have h7 := from_strip (by decide) (by decide) band18_7
  have h8 := from_strip (by decide) (by decide) band18_8
  have h9 := from_strip (by decide) (by decide) band18_9
  have h10 := from_strip (by decide) (by decide) band18_10
  have h11 := from_strip (by decide) (by decide) band18_11
  have h12 := from_strip (by decide) (by decide) band18_12
  have h13 := from_strip (by decide) (by decide) band18_13
  have h14 := from_strip (by decide) (by decide) band18_14
  exact (join_t (join_t (join_t (join_t (join_t (join_t (join_t (join_t (join_t (join_t (join_t (join_t (join_t (join_t h0 h1) h2) h3) h4) h5) h6) h7) h8) h9) h10) h11) h12) h13) h14)

end Zolotarev.Seven.Direct.Grid
