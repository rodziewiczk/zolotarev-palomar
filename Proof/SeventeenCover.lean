module

public import Proof.SeventeenStrip0
public import Proof.SeventeenStrip1
public import Proof.SeventeenStrip2
public import Proof.SeventeenStrip3
public import Proof.SevenMeshCover

@[expose] public section

namespace Zolotarev.Seven.Direct.Grid

theorem cover17 : Covers test17 917504 5636096 0 137625600 := by
  have h0 := from_strip (by decide) (by decide) band17_0
  have h1 := from_strip (by decide) (by decide) band17_1
  have h2 := from_strip (by decide) (by decide) band17_2
  have h3 := from_strip (by decide) (by decide) band17_3
  have h4 := from_strip (by decide) (by decide) band17_4
  have h5 := from_strip (by decide) (by decide) band17_5
  have h6 := from_strip (by decide) (by decide) band17_6
  have h7 := from_strip (by decide) (by decide) band17_7
  have h8 := from_strip (by decide) (by decide) band17_8
  have h9 := from_strip (by decide) (by decide) band17_9
  have h10 := from_strip (by decide) (by decide) band17_10
  have h11 := from_strip (by decide) (by decide) band17_11
  have h12 := from_strip (by decide) (by decide) band17_12
  exact (join_t (join_t (join_t (join_t (join_t (join_t (join_t (join_t (join_t (join_t (join_t (join_t h0 h1) h2) h3) h4) h5) h6) h7) h8) h9) h10) h11) h12)

end Zolotarev.Seven.Direct.Grid
