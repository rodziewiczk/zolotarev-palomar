module

public import Proof.LargeScalar

@[expose] public section

noncomputable section
namespace Zolotarev.Large
open MeasureTheory Set Real BerryEsseen Match Phase Frequency Bridge Seven.Smoothing
open Central (gauss)

def model (v : ℝ) :=
  16*v^2*gauss (5.4*v) + (1/8)*v^2*gauss (3*v) + gauss (6*v)

variable {s l : ℝ}

lemma kernel_low (hl : 16 ≤ l) (hs : s ∈ Ioo 0 τ) :
    16*kernel l s ≤ 16*gauss (5.4*(l*s)) + 1/8*gauss (3*(l*s)) := by
  rcases le_or_gt s (1/8) with h|h
  · apply le_add_of_le_of_nonneg _ (by unfold gauss; positivity)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [kernel,gauss,exp_le_exp]
    have hi := line_lb (show 6*s ≤ 3/4 by linarith) (by norm_num)
    linarith only [mul_le_mul_of_nonneg_left hi (sq_nonneg l),sq_nonneg (l*s)]
  · apply le_add_of_nonneg_of_le (by unfold gauss; positivity)
    have hi := line_lb (show 6*s ≤ 9/4 by linarith [hs.2,show τ=3/8 from rfl]) (by norm_num)
    have hx : 2 ≤ l*s := by nlinarith
    have hg : -(l^2*largeProfile (6*s)/2) + 8 ≤ -(3*(l*s))^2/2 := by
      have hh : 4 ≤ (l*s)^2 := by nlinarith
      linarith only [mul_le_mul_of_nonneg_left hi (sq_nonneg l),hh]
    have he : 128 ≤ exp 8 := by
      rw [show (8:ℝ) = (8:ℕ)*(1:ℝ) by norm_num,exp_nat_mul]
      have h₀ : 2 ≤ exp 1 := by linarith [add_one_le_exp (1:ℝ)]
      exact (by norm_num : (128:ℝ) ≤ 2^8).trans (pow_le_pow_left₀ (by norm_num) h₀ 8)
    have ht := exp_le_exp.mpr hg
    rw [exp_add] at ht
    unfold kernel gauss
    linarith only [ht,mul_le_mul_of_nonneg_left he (exp_pos (-(l^2*largeProfile (6*s)/2))).le]

lemma low_model (hl : 16 ≤ l) (hs : s ∈ Ioo 0 τ) : low l s ≤ model (l*s) := by
  have hh : normal l s = gauss (6*(l*s)) := by unfold normal gauss;congr 1;ring
  rw [low,model,hh]
  refine add_le_add ?_ (mul_le_of_le_one_left (exp_pos _).le (norm_coarse hs))
  have hk : 0 < kernel l s := exp_pos _
  linarith only [mul_le_mul_of_nonneg_right (kernel_low hl hs) (sq_nonneg (l*s)),
    mul_le_mul_of_nonneg_right (pole_coarse hs) (show 0 ≤ (l*s)^2 * kernel l s by positivity)]

lemma high_model (l : ℝ) (hs : s ∈ Ioo τ 1) :
    high l s ≤ 2*(1-s)*exp (-2*(l*(1-s))^2) := by
  have hp := hs.2
  rw [high]
  refine mul_le_mul (arc_coarse hs) ?_ (exp_pos _).le (by linarith)
  rw [kernel,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (high_profile hs) (sq_nonneg l)]

end Zolotarev.Large
