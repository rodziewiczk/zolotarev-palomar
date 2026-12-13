module

public import Proof.NineMStrip0
public import Proof.NineMStrip1
public import Proof.NineMStrip2
public import Proof.SevenMeshCover

@[expose] public section

namespace Zolotarev.Seven.Direct.Grid

theorem cover9M : Covers test9M 917504 5636096 0 85196800 := by
  have h0 := from_strip (by decide) (by decide) band9M_0
  have h1 := from_strip (by decide) (by decide) band9M_1
  have h2 := from_strip (by decide) (by decide) band9M_2
  have h3 := from_strip (by decide) (by decide) band9M_3
  have h4 := from_strip (by decide) (by decide) band9M_4
  have h5 := from_strip (by decide) (by decide) band9M_5
  have h6 := from_strip (by decide) (by decide) band9M_6
  have h7 := from_strip (by decide) (by decide) band9M_7
  have h8 := from_strip (by decide) (by decide) band9M_8
  have h9 := from_strip (by decide) (by decide) band9M_9
  have h10 := from_strip (by decide) (by decide) band9M_10
  have h11 := from_strip (by decide) (by decide) band9M_11
  have h12 := from_strip (by decide) (by decide) band9M_12
  have h13 := from_strip (by decide) (by decide) band9M_13
  exact (join_t (join_t (join_t (join_t (join_t (join_t (join_t (join_t (join_t (join_t (join_t (join_t (join_t h0 h1) h2) h3) h4) h5) h6) h7) h8) h9) h10) h11) h12) h13)

end Zolotarev.Seven.Direct.Grid
