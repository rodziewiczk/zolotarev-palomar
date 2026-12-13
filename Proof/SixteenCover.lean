module

public import Proof.SixteenStrip0
public import Proof.SixteenStrip1
public import Proof.SixteenStrip2
public import Proof.SixteenStrip3
public import Proof.SevenMeshCover

@[expose] public section

namespace Zolotarev.Seven.Direct.Grid

theorem cover16 : Covers test16 917504 5636096 0 131072000 := by
  have h0 := from_strip (by decide) (by decide) band16_0
  have h1 := from_strip (by decide) (by decide) band16_1
  have h2 := from_strip (by decide) (by decide) band16_2
  have h3 := from_strip (by decide) (by decide) band16_3
  have h4 := from_strip (by decide) (by decide) band16_4
  have h5 := from_strip (by decide) (by decide) band16_5
  have h6 := from_strip (by decide) (by decide) band16_6
  have h7 := from_strip (by decide) (by decide) band16_7
  have h8 := from_strip (by decide) (by decide) band16_8
  have h9 := from_strip (by decide) (by decide) band16_9
  have h10 := from_strip (by decide) (by decide) band16_10
  have h11 := from_strip (by decide) (by decide) band16_11
  have h12 := from_strip (by decide) (by decide) band16_12
  exact (join_t (join_t (join_t (join_t (join_t (join_t (join_t (join_t (join_t (join_t (join_t (join_t h0 h1) h2) h3) h4) h5) h6) h7) h8) h9) h10) h11) h12)

end Zolotarev.Seven.Direct.Grid
