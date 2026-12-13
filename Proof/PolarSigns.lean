module

public import Proof.PolarPoly

@[expose] public section

/-! Four polynomial signs on one rectangle. The linear arithmetic step
uses only products of nonnegative powers of the distances to its sides. -/
noncomputable section
namespace Zolotarev.Projection
open Real Set
variable {v y p z : ℝ}

set_option maxHeartbeats 4200000

theorem log_minor (hv : v ∈ Icc (0.13:ℝ) (1/4)) (hz : z ∈ Icc (0:ℝ) 4) :
    (1-2*v*coL z)*logSlope v (-0.000018) z ≤ siL z := by
  have ha := sub_nonneg.mpr hv.1
  have hb := sub_nonneg.mpr hv.2
  have hc := hz.1
  have hd := sub_nonneg.mpr hz.2
  have pos (i j : ℕ) :
      0 ≤ (v-0.13)^i*(1/4-v)^(5-i)*z^(4+j)*(4-z)^(4-j) := by positivity
  unfold siL siU logSlope c4 c6 c8 coL
  linarith only [
    pos 0 0, pos 0 1, pos 0 2, pos 0 3, pos 0 4,
    pos 1 0, pos 1 1, pos 1 2, pos 1 3, pos 1 4,
    pos 2 0, pos 2 1, pos 2 2, pos 2 3, pos 2 4,
    pos 3 0, pos 3 1, pos 3 2, pos 3 3, pos 3 4,
    pos 4 0, pos 4 1, pos 4 2, pos 4 3, pos 4 4,
    pos 5 0, pos 5 1, pos 5 2, pos 5 3, pos 5 4]

theorem log_major (hv : v ∈ Icc (0.13:ℝ) (1/4)) (hz : z ∈ Icc (0:ℝ) 4) :
    siU z ≤ (1-2*v*coU z)*logSlope v 0.000016 z := by
  have ha := sub_nonneg.mpr hv.1
  have hb := sub_nonneg.mpr hv.2
  have hc := hz.1
  have hd := sub_nonneg.mpr hz.2
  have pos (i j : ℕ) :
      0 ≤ (v-0.13)^i*(1/4-v)^(4-i)*z^(4+j)*(4-z)^(5-j) := by positivity
  unfold siU logSlope c4 c6 c8 coU coL
  linarith only [
    pos 0 0, pos 0 1, pos 0 2, pos 0 3, pos 0 4, pos 0 5,
    pos 1 0, pos 1 1, pos 1 2, pos 1 3, pos 1 4, pos 1 5,
    pos 2 0, pos 2 1, pos 2 2, pos 2 3, pos 2 4, pos 2 5,
    pos 3 0, pos 3 1, pos 3 2, pos 3 3, pos 3 4, pos 3 5,
    pos 4 0, pos 4 1, pos 4 2, pos 4 3, pos 4 4, pos 4 5]

theorem arg_minor (hv : v ∈ Icc (0.13:ℝ) (1/4)) (hz : z ∈ Icc (0:ℝ) 4) :
    (1-2*v*coL z)*(z*argSlope v (-0.00006) z) ≤ coL z := by
  have ha := sub_nonneg.mpr hv.1
  have hb := sub_nonneg.mpr hv.2
  have hc := hz.1
  have hd := sub_nonneg.mpr hz.2
  have pos (i j : ℕ) :
      0 ≤ (v-0.13)^i*(1/4-v)^(4-i)*z^(4+j)*(4-z)^(4-j) := by positivity
  unfold argSlope d5 d7 coL
  linarith only [
    pos 0 0, pos 0 1, pos 0 2, pos 0 3, pos 0 4,
    pos 1 0, pos 1 1, pos 1 2, pos 1 3, pos 1 4,
    pos 2 0, pos 2 1, pos 2 2, pos 2 3, pos 2 4,
    pos 3 0, pos 3 1, pos 3 2, pos 3 3, pos 3 4,
    pos 4 0, pos 4 1, pos 4 2, pos 4 3, pos 4 4]

theorem arg_major (hv : v ∈ Icc (0.13:ℝ) (1/4)) (hz : z ∈ Icc (0:ℝ) 4) :
    coU z ≤ (1-2*v*coU z)*(z*argSlope v 0.00035 z) := by
  have ha := sub_nonneg.mpr hv.1
  have hb := sub_nonneg.mpr hv.2
  have hc := hz.1
  have hd := sub_nonneg.mpr hz.2
  have pos (i j : ℕ) :
      0 ≤ (v-0.13)^i*(1/4-v)^(3-i)*z^(4+j)*(4-z)^(5-j) := by positivity
  unfold argSlope d5 d7 coU coL
  linarith only [
    pos 0 0, pos 0 1, pos 0 2, pos 0 3, pos 0 4, pos 0 5,
    pos 1 0, pos 1 1, pos 1 2, pos 1 3, pos 1 4, pos 1 5,
    pos 2 0, pos 2 1, pos 2 2, pos 2 3, pos 2 4, pos 2 5,
    pos 3 0, pos 3 1, pos 3 2, pos 3 3, pos 3 4, pos 3 5]

end Zolotarev.Projection
