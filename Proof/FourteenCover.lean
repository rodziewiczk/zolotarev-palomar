module

public import Proof.FourteenStrip0
public import Proof.FourteenStrip1
public import Proof.FourteenStrip2
public import Proof.FourteenStrip3
public import Proof.FourteenStrip4
public import Proof.SevenMeshCover

@[expose] public section

namespace Zolotarev.Seven.Direct.Grid

theorem cover14 : Covers test14 917504 5636096 0 117964800 := by
  have h0 := from_strip (by decide) (by decide) band14_0
  have h1 := from_strip (by decide) (by decide) band14_1
  have h2 := from_strip (by decide) (by decide) band14_2
  have h3 := from_strip (by decide) (by decide) band14_3
  have h4 := from_strip (by decide) (by decide) band14_4
  have h5 := from_strip (by decide) (by decide) band14_5
  have h6 := from_strip (by decide) (by decide) band14_6
  have h7 := from_strip (by decide) (by decide) band14_7
  have h8 := from_strip (by decide) (by decide) band14_8
  have h9 := from_strip (by decide) (by decide) band14_9
  have h10 := from_strip (by decide) (by decide) band14_10
  have h11 := from_strip (by decide) (by decide) band14_11
  have h12 := from_strip (by decide) (by decide) band14_12
  have h13 := from_strip (by decide) (by decide) band14_13
  have h14 := from_strip (by decide) (by decide) band14_14
  have h15 := from_strip (by decide) (by decide) band14_15
  have h16 := from_strip (by decide) (by decide) band14_16
  exact (join_t (join_t (join_t (join_t (join_t (join_t (join_t (join_t (join_t (join_t (join_t (join_t (join_t (join_t (join_t (join_t h0 h1) h2) h3) h4) h5) h6) h7) h8) h9) h10) h11) h12) h13) h14) h15) h16)

end Zolotarev.Seven.Direct.Grid
