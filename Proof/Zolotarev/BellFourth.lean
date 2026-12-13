module

public import Proof.Zolotarev.Bell

@[expose] public section

/-!
An elementary fourth-derivative estimate for the normal primitive.
The lower bound exp(z²/2) ≥ (1+z²/8)⁴ gives enough room on both rays.
-/

noncomputable section
namespace Zolotarev.Cut

open Real Set

lemma fourth_lower (z : ℝ) (hz : 0 ≤ z) :
    3*z-z^3 ≤ (8/5)*(1+z^2/2) := by
  have hh : 0 ≤ (z-3/4)^2*(z+3/2) := by positivity
  nlinarith [sq_nonneg (z-105/128)]

lemma fourth_upper (z : ℝ) (hz : 0 ≤ z) :
    z^3-3*z ≤ (8/5)*(1+z^2/8)^4 := by
  have hu : z^3 ≤ 3/20*z^4+5/3*z^2 := by
    nlinarith [sq_nonneg (3*z^2-10*z)]
  have he : (13/15)*z^2 ≤ 3*z+z^6/80 := by
    rcases le_total z 3 with hl|hl
    · nlinarith [pow_nonneg hz 6]
    · have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hl 4) (sq_nonneg z)
      nlinarith
  linarith [pow_nonneg hz 8]

lemma fourth_pos (z : ℝ) (hz : 0 ≤ z) : |z^3-3*z| ≤ 8/5*exp (z^2/2) := by
  rw [abs_le]
  constructor
  · linarith [fourth_lower z hz,add_one_le_exp (z^2/2)]
  · have he : exp (z^2/2) = (exp (z^2/8))^4 := by
      rw [← exp_nat_mul]
      push_cast
      congr 1
      ring
    rw [he]
    exact (fourth_upper z hz).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp (z^2/8)]) 4) (by norm_num))

theorem fourth_bound (z : ℝ) : |(z^3-3*z)*exp (-(z^2/2))| ≤ 8/5 := by
  rw [abs_mul,abs_of_pos (exp_pos _),exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  rcases le_total 0 z with h|h
  · exact fourth_pos _ h
  · have hh := fourth_pos _ (neg_nonneg.mpr h)
    rwa [neg_sq,show (-z)^3-3*(-z) = -(z^3-3*z) by ring,abs_neg] at hh

end Zolotarev.Cut
