module

public import Proof.SevenMeshCover
public import Proof.SixBand0
public import Proof.SixBand1
public import Proof.SixBand2
public import Proof.SixBand3
public import Proof.SixBand4
public import Proof.SixBand5
public import Proof.SixBand6
public import Proof.SixBand7
public import Proof.SixBand8

@[expose] public section

namespace Zolotarev.Seven.Direct.Grid
open Set
variable {u t : ℝ}

theorem locate_six (hp : u ∈ band) (ht : t ∈ Icc (-3:ℝ) 10) : Located sixTests u t := by
  have h0 := from_strip (by decide) (by decide) sixStrip0
  have h1 := from_strip (by decide) (by decide) sixStrip1
  have h2 := from_strip (by decide) (by decide) sixStrip2
  have h3 := from_strip (by decide) (by decide) sixStrip3
  have h4 := from_strip (by decide) (by decide) sixStrip4
  have h5 := from_strip (by decide) (by decide) sixStrip5
  have h6 := from_strip (by decide) (by decide) sixStrip6
  have h7 := from_strip (by decide) (by decide) sixStrip7
  have h8 := from_strip (by decide) (by decide) sixStrip8
  have hh := join_t (join_t (join_t (join_t (join_t (join_t (join_t (join_t h0 h1) h2) h3) h4) h5) h6) h7) h8
  apply hh
  · rw [show point 917504 = 0.14 by norm_num [point,unit],
      show point 5636096 = 0.86 by norm_num [point,unit]]
    exact hp
  · rw [show time 0 = -3 by norm_num [time,point],show time 85196800 = 10 by norm_num [time,point,unit]]
    exact ht
  · exact Or.inl (by decide)

end Zolotarev.Seven.Direct.Grid
