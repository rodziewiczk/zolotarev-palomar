module

public import Proof.TwoBinary

@[expose] public section

noncomputable section
namespace Zolotarev.Two
open MeasureTheory Set Real BerryEsseen Bridge Cut

lemma scale_bounds : 0.56418*normalScale ≤ √2 ∧ √2 ≤ 0.5642*normalScale := by
  have he : normalScale^2 = 2*π := Real.sq_sqrt (by positivity)
  have h := normalScale_pos
  have hs := sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  constructor
  · nlinarith [Real.pi_lt_d6,Real.sqrt_nonneg (2:ℝ)]
  · nlinarith [Real.pi_gt_d6]

lemma G_lower {b : ℝ} (hb : 0 ≤ b) (hu : b ≤ 1.25) :
    1/2+0.56418*(b-b^3/3) ≤ G b := by
  have hx := gaussian_cubic (neg_nonpos.mpr (show 0 ≤ √2*b by positivity))
  rw [gaussianCDF_neg] at hx
  have h : 0 ≤ b-b^3/3 := by nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb hu 2) hb]
  rw [G]
  apply le_of_mul_le_mul_left _ normalScale_pos
  linarith only [hx,mul_le_mul_of_nonneg_right scale_bounds.1 h,
    congrArg (fun z : ℝ => z*√2*b^3) (sq_sqrt (by norm_num : (0:ℝ) ≤ 2))]

lemma G_linear {b : ℝ} (hb : 0 ≤ b) : G b ≤ 1/2+0.5642*b := by
  let f (z : ℝ) := z-normalScale*gaussianCDF z
  have hd (z : ℝ) : HasDerivAt f (1-exp (-(z^2/2))) z :=
    (hasDerivAt_id' z).sub (normal_bell z)
  have hm : Monotone f := monotone_of_deriv_nonneg (fun z => (hd z).differentiableAt)
    (fun z => by rw [(hd z).deriv];exact sub_nonneg.mpr (exp_le_one_iff.mpr (by nlinarith)))
  have he := hm (show 0 ≤ √2*b by positivity)
  have h0 := gaussianCDF_neg 0
  rw [neg_zero] at h0
  dsimp [f] at he
  rw [G]
  apply le_of_mul_le_mul_left _ normalScale_pos
  linarith only [he,congrArg (fun z : ℝ => normalScale*z) h0,mul_le_mul_of_nonneg_right scale_bounds.2 hb]

lemma cost_min : 0.25165 ≤ cost := by
  refine le_min ?_ (by norm_num)
  have hn := G_lower (by norm_num : (0:ℝ) ≤ 39/760) (by norm_num)
  have hr : R (39/760) = 761/760 := by
    nlinarith [radius (39/760),rpos (39/760)]
  have he := reference (39/760)
  unfold third atom u at he
  rw [hr] at he
  generalize CQ 2/√2 = a at *
  linarith only [he,hn]

lemma cost_max : cost ≤ 0.252 := min_le_right _ _
lemma cost_CQ : √2 * cost ≤ CQ 2 := by
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity)).mp (min_le_left _ _)

end Zolotarev.Two
