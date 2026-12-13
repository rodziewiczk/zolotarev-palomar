module

public import Proof.PolarPoly

@[expose] public section

/-! Uniform bounds for both logarithmic remainders. -/
noncomputable section
namespace Zolotarev.Projection
open Real Set
variable {v y p z : ℝ}
variable {a : ℝ}

set_option maxHeartbeats 800000

lemma log_low (hv : v ∈ Icc (0.13:ℝ) (1/4)) (hz : z ∈ Icc (0:ℝ) 4)
    (ha : -0.000018 ≤ a) : -0.02 ≤ logPoly v a z := by
  have hl := sub_nonneg.mpr hv.1
  have hb := sub_nonneg.mpr hv.2
  have hc := hz.1
  have hd := sub_nonneg.mpr hz.2
  have pos (i j : ℕ) :
      0 ≤ (v-0.13)^i*(1/4-v)^(3-i)*z^j*(4-z)^(3-j) := by positivity
  unfold logPoly c4 c6 c8
  linarith only [mul_le_mul_of_nonneg_right ha (pow_nonneg hc 3),
    pos 0 0, pos 0 1, pos 0 2, pos 0 3,
    pos 1 0, pos 1 1, pos 1 2, pos 1 3,
    pos 2 0, pos 2 1, pos 2 2, pos 2 3,
    pos 3 0, pos 3 1, pos 3 2, pos 3 3]

lemma log_high (hv : v ∈ Icc (0.13:ℝ) (1/4)) (hz : z ∈ Icc (0:ℝ) 4)
    (ha : a ≤ 0.000016) : logPoly v a z ≤ 0.05 := by
  have hl := sub_nonneg.mpr hv.1
  have hb := sub_nonneg.mpr hv.2
  have hc := hz.1
  have hd := sub_nonneg.mpr hz.2
  have pos (i j : ℕ) :
      0 ≤ (v-0.13)^i*(1/4-v)^(3-i)*z^j*(4-z)^(3-j) := by positivity
  unfold logPoly c4 c6 c8
  linarith only [mul_le_mul_of_nonneg_right ha (pow_nonneg hc 3),
    pos 0 0, pos 0 1, pos 0 2, pos 0 3,
    pos 1 0, pos 1 1, pos 1 2, pos 1 3,
    pos 2 0, pos 2 1, pos 2 2, pos 2 3,
    pos 3 0, pos 3 1, pos 3 2, pos 3 3]

lemma arg_low (hv : v ∈ Icc (0.13:ℝ) (1/4)) (hz : z ∈ Icc (0:ℝ) 4)
    (ha : -0.00006 ≤ a) : -0.04 ≤ argPoly v a z := by
  have hl := sub_nonneg.mpr hv.1
  have hb := sub_nonneg.mpr hv.2
  have hc := hz.1
  have hd := sub_nonneg.mpr hz.2
  have pos (i j : ℕ) :
      0 ≤ (v-0.13)^i*(1/4-v)^(2-i)*z^j*(4-z)^(2-j) := by positivity
  unfold argPoly d5 d7
  linarith only [mul_le_mul_of_nonneg_right ha (pow_nonneg hc 2),
    pos 0 0, pos 0 1, pos 0 2,
    pos 1 0, pos 1 1, pos 1 2,
    pos 2 0, pos 2 1, pos 2 2]

lemma arg_high (hv : v ∈ Icc (0.13:ℝ) (1/4)) (hz : z ∈ Icc (0:ℝ) 4)
    (ha : a ≤ 0.00035) : argPoly v a z ≤ 0.04 := by
  have hl := sub_nonneg.mpr hv.1
  have hb := sub_nonneg.mpr hv.2
  have hc := hz.1
  have hd := sub_nonneg.mpr hz.2
  have pos (i j : ℕ) :
      0 ≤ (v-0.13)^i*(1/4-v)^(2-i)*z^j*(4-z)^(2-j) := by positivity
  unfold argPoly d5 d7
  linarith only [mul_le_mul_of_nonneg_right ha (pow_nonneg hc 2),
    pos 0 0, pos 0 1, pos 0 2,
    pos 1 0, pos 1 1, pos 1 2,
    pos 2 0, pos 2 1, pos 2 2]

end Zolotarev.Projection
