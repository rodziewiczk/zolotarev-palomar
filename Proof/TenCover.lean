module

public import Proof.TenStrip0
public import Proof.TenStrip1
public import Proof.SevenMeshCover

@[expose] public section

namespace Zolotarev.Seven.Direct.Grid

theorem cover10 : Covers test10 917504 5636096 0 91750400 := by
  have h0 := from_strip (by decide) (by decide) band10_0
  have h1 := from_strip (by decide) (by decide) band10_1
  have h2 := from_strip (by decide) (by decide) band10_2
  have h3 := from_strip (by decide) (by decide) band10_3
  have h4 := from_strip (by decide) (by decide) band10_4
  have h5 := from_strip (by decide) (by decide) band10_5
  have h6 := from_strip (by decide) (by decide) band10_6
  have h7 := from_strip (by decide) (by decide) band10_7
  have h8 := from_strip (by decide) (by decide) band10_8
  exact (join_t (join_t (join_t (join_t (join_t (join_t (join_t (join_t h0 h1) h2) h3) h4) h5) h6) h7) h8)

end Zolotarev.Seven.Direct.Grid
