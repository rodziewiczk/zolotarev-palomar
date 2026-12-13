module

public import Proof.TwoIntervals

@[expose] public section

noncomputable section
namespace Zolotarev.Two
open MeasureTheory Set Real BerryEsseen Bridge Cut Truncation Match

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {b : ℝ}

lemma root_bound {x : ℝ} (hx : 0 ≤ x) :
    0.62^2*(1+x^2) ≤ (1+(x-1)^2*(x+1/2)/4)^2 := by
  rcases le_total x 1 with h|h
  · have he : 1 ≤ 1+(x-1)^2*(x+1/2)/4 := le_add_of_nonneg_right (by positivity)
    linarith only [pow_le_pow_left₀ hx h 2,pow_le_pow_left₀ zero_le_one he 2]
  rcases le_total x 1.47 with hh|hh
  · let j := 1.47-x
    have hj : 0 ≤ j := by unfold j;linarith
    have he (n : ℕ) := mul_nonneg (pow_nonneg hj n) (show 0 ≤ 0.47-j by unfold j;linarith)
    rw [show x = 1.47-j by unfold j;ring]
    linarith only [hj,he 0,he 2,he 4,sq_nonneg j,pow_nonneg hj 4,pow_nonneg hj 6]
  let j := x-1.47
  have hj : 0 ≤ j := by unfold j;linarith
  rw [show x = 1.47+j by unfold j;ring]
  linarith only [hj,sq_nonneg j,pow_nonneg hj 3,pow_nonneg hj 4,pow_nonneg hj 5,pow_nonneg hj 6]

lemma right_tail {p : ℝ} (hp : p ∈ Icc (1/2:ℝ) 1) (b x : ℝ) :
    2*(1-p)*(0.62/R b*(x+b)-1) ≤ 1/4*excess x := by
  have hr := rpos b
  have hh : 0 ≤ excess x := by unfold excess;positivity
  have hs : (x+b)^2 ≤ R b^2*(1+|x|^2) := by
    rw [radius,sq_abs]
    linarith only [sq_nonneg (b*x-1)]
  have he : 0.62/R b*(x+b) ≤ 1+excess x/4 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hr]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow]
    unfold excess
    linarith only [hs,mul_le_mul_of_nonneg_left (root_bound (abs_nonneg x)) (sq_nonneg (R b))]
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ 1-p by linarith [hp.2]),
    mul_le_mul_of_nonneg_right hp.1 hh]

theorem right (hm : Standard μ) (hb : b ∈ Icc (0.28:ℝ) 1.04) (hp : 1/2 ≤ mass μ b) :
    G b ≤ prob μ b+cost*ρ μ := by
  have hr := rpos b
  have he := linear_rank hm (show 0 ≤ 0.62/R b by positivity) (show (0:ℝ) ≤ 1/4 by norm_num)
    (right_tail ⟨hp,(mass_mem μ b).2⟩ b)
  have hc : 0.62/R b*meanRad μ b ≤ 0.62 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hr]
    linarith only [meanRad_upper hm b]
  have hg := right_line hb
  rw [u,← mul_div_assoc,← div_mul_eq_mul_div] at hg
  linarith only [he,hg,mul_le_mul_of_nonneg_left hc (show 0 ≤ 2*mass μ b-1 by linarith),
    sq_nonneg (mass μ b-0.62),mul_le_mul_of_nonneg_right cost_min
      (show 0 ≤ ρ μ by linarith [rho_min hm]),rho_min hm]

end Zolotarev.Two
