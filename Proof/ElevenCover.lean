module

public import Proof.ElevenStrip0
public import Proof.ElevenStrip1
public import Proof.ElevenStrip2
public import Proof.SevenMeshCover

@[expose] public section

namespace Zolotarev.Seven.Direct.Grid

theorem cover11 : Covers test11 917504 5636096 0 98304000 := by
  have h0 := from_strip (by decide) (by decide) band11_0
  have h1 := from_strip (by decide) (by decide) band11_1
  have h2 := from_strip (by decide) (by decide) band11_2
  have h3 := from_strip (by decide) (by decide) band11_3
  have h4 := from_strip (by decide) (by decide) band11_4
  have h5 := from_strip (by decide) (by decide) band11_5
  have h6 := from_strip (by decide) (by decide) band11_6
  have h7 := from_strip (by decide) (by decide) band11_7
  have h8 := from_strip (by decide) (by decide) band11_8
  have h9 := from_strip (by decide) (by decide) band11_9
  exact (join_t (join_t (join_t (join_t (join_t (join_t (join_t (join_t (join_t h0 h1) h2) h3) h4) h5) h6) h7) h8) h9)

end Zolotarev.Seven.Direct.Grid
