module

public import Proof.TwelveStrip0
public import Proof.TwelveStrip1
public import Proof.TwelveStrip2
public import Proof.SevenMeshCover

@[expose] public section

namespace Zolotarev.Seven.Direct.Grid

theorem cover12 : Covers test12 917504 5636096 0 104857600 := by
  have h0 := from_strip (by decide) (by decide) band12_0
  have h1 := from_strip (by decide) (by decide) band12_1
  have h2 := from_strip (by decide) (by decide) band12_2
  have h3 := from_strip (by decide) (by decide) band12_3
  have h4 := from_strip (by decide) (by decide) band12_4
  have h5 := from_strip (by decide) (by decide) band12_5
  have h6 := from_strip (by decide) (by decide) band12_6
  have h7 := from_strip (by decide) (by decide) band12_7
  have h8 := from_strip (by decide) (by decide) band12_8
  have h9 := from_strip (by decide) (by decide) band12_9
  have h10 := from_strip (by decide) (by decide) band12_10
  have h11 := from_strip (by decide) (by decide) band12_11
  exact (join_t (join_t (join_t (join_t (join_t (join_t (join_t (join_t (join_t (join_t (join_t h0 h1) h2) h3) h4) h5) h6) h7) h8) h9) h10) h11)

end Zolotarev.Seven.Direct.Grid
