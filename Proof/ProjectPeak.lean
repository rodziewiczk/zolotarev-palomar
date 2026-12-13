module

public import Proof.ProjectSine

@[expose] public section

/-! A Gaussian and its first and third derivatives. The positive
part of a parabola controls the gain at every real displacement. -/
noncomputable section
namespace Zolotarev.Projection
open MeasureTheory ProbabilityTheory Filter Set Real BerryEsseen Bridge Central
open scoped Topology

def plane (w x u : ℝ) := (5/8*wave0 x u - w/24*oddWave x u)/(2*π)
def profile (w x : ℝ) := exp (-(x^2/2))*(5/8-w*x*(5-x^2)/24)
def bonus (z : ℝ) := max 0 (-5/24*z-5/16*z^2)

lemma plane_int (w x : ℝ) : IntegrableOn (plane w x) (Ioi 0) :=
  (((wave0_int x).const_mul (5/8:ℝ)).sub ((odd_int x).const_mul (w/24))).div_const _

lemma plane_eq (w x : ℝ) :
    normalScale * (∫ u in Ioi (0:ℝ), plane w x u) = profile w x/2 := by
  unfold plane
  rw [integral_div,integral_sub ((wave0_int x).const_mul (5/8:ℝ)) ((odd_int x).const_mul (w/24)),
    integral_const_mul,integral_const_mul,odd_transform,
    show (∫ u in Ioi (0:ℝ), wave0 x u) = _ from integral_Ioi_cos_mul_exp_neg_sq_div_two x,
    gaussianPDFReal_def,normalScale,profile]
  simp only [NNReal.coe_one,sub_zero,mul_one,neg_div]
  field_simp

lemma bonus_le (z : ℝ) : bonus z ≤ 5/144 := by
  rw [bonus,max_le_iff]
  exact ⟨by norm_num,by linarith only [sq_nonneg (3*z+1)]⟩

lemma bonus_vanish {z : ℝ} (hz : z ≤ -(2/3:ℝ) ∨ 0 ≤ z) : bonus z = 0 := by
  unfold bonus
  apply max_eq_left
  rcases hz with h|h
  · nlinarith only [h]
  · linarith only [h,sq_nonneg z]

lemma profile_pos {w x : ℝ} (hw : w ∈ Icc (0:ℝ) 1) (hx : 0 ≤ x) :
    profile w x ≤ 5/8 := by
  rw [profile,exp_neg,inv_mul_eq_div,div_le_iff₀ (exp_pos _)]
  have he := quadratic_le_exp_of_nonneg (by positivity : 0 ≤ x^2/2)
  have hc : w*x^3 ≤ x^3 := mul_le_of_le_one_left (by positivity) hw.2
  linarith only [he,hc,mul_nonneg hw.1 hx,sq_nonneg (x^2-x),sq_nonneg x,pow_nonneg hx 4]

theorem profile_le {w : ℝ} (hw : w ∈ Icc (0:ℝ) 1) (z : ℝ) :
    profile w (z*w) ≤ 5/8+w^2*bonus z := by
  have hb : 0 ≤ bonus z := le_max_left _ _
  rcases le_total 0 z with h|h
  · exact (profile_pos hw (mul_nonneg h hw.1)).trans
      (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hb))
  rw [profile,exp_neg,inv_mul_eq_div,div_le_iff₀ (exp_pos _)]
  have he := add_one_le_exp ((z*w)^2/2)
  have hv := mul_le_mul_of_nonneg_left he
    (show 0 ≤ 5/8+w^2*bonus z by positivity)
  have hh : -5/24*z-5/16*z^2 ≤ bonus z := le_max_right _ _
  have hz : z^3 ≤ 0 := by linarith only [mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg z)]
  refine le_trans ?_ hv
  linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg w),
    mul_nonpos_of_nonpos_of_nonneg hz (show 0 ≤ w^4 by positivity),
    mul_nonneg (show 0 ≤ w^4*z^2 by positivity) hb]

end Zolotarev.Projection
