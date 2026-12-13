module

public import Proof.NineTStrip0
public import Proof.NineTStrip1
public import Proof.NineTStrip2
public import Proof.SevenMeshCover

@[expose] public section

namespace Zolotarev.Seven.Direct.Grid

theorem cover9T : Covers test9T 917504 5636096 0 85196800 := by
  have h0 := from_strip (by decide) (by decide) band9T_0
  have h1 := from_strip (by decide) (by decide) band9T_1
  have h2 := from_strip (by decide) (by decide) band9T_2
  have h3 := from_strip (by decide) (by decide) band9T_3
  have h4 := from_strip (by decide) (by decide) band9T_4
  have h5 := from_strip (by decide) (by decide) band9T_5
  have h6 := from_strip (by decide) (by decide) band9T_6
  have h7 := from_strip (by decide) (by decide) band9T_7
  have h8 := from_strip (by decide) (by decide) band9T_8
  have h9 := from_strip (by decide) (by decide) band9T_9
  have h10 := from_strip (by decide) (by decide) band9T_10
  have h11 := from_strip (by decide) (by decide) band9T_11
  have h12 := from_strip (by decide) (by decide) band9T_12
  have h13 := from_strip (by decide) (by decide) band9T_13
  have h14 := from_strip (by decide) (by decide) band9T_14
  exact (join_t (join_t (join_t (join_t (join_t (join_t (join_t (join_t (join_t (join_t (join_t (join_t (join_t (join_t h0 h1) h2) h3) h4) h5) h6) h7) h8) h9) h10) h11) h12) h13) h14)

end Zolotarev.Seven.Direct.Grid
