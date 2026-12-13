module

public import Proof.LargeScale

@[expose] public section

/-! The real part of the quadratic remainder is nonnegative.
Subtracting the positive Gaussian remainder therefore costs at most
its square in the squared norm. -/
noncomputable section
namespace Zolotarev.Span
open MeasureTheory Set Real BerryEsseen Match Phase Frequency Bridge Seven.Smoothing Large

variable {P : ProbabilityMeasure ℝ} {n : ℕ} {u b s : ℝ}

lemma real_lower (hP : StandardizedLaw P) (u : ℝ) :
    1-u^2/2 ≤ (marginalCharFun P u).re := by
  let μ : Measure ℝ := P
  have hi : Integrable (fun x : ℝ => Complex.exp ((u : ℂ) * (x : ℂ) * Complex.I)) μ := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  rw [marginalCharFun_apply]
  refine le_trans ?_ (integral_re hi).le
  have hi₂ := (integrable_const (1 : ℝ) (μ := μ)).sub (hP.integrable_sq.const_mul (u^2/2))
  have he : ∫ x : ℝ, 1-u^2/2*x^2 ∂μ = 1-u^2/2 := by
    rw [integral_sub (integrable_const _) (hP.integrable_sq.const_mul _),
      integral_const_mul, hP.second_moment_one]
    simp
  rw [← he]
  refine integral_mono hi₂ hi.re fun x => ?_
  change 1-u^2/2*x^2 ≤ (Complex.exp ((u : ℂ)*x*Complex.I)).re
  rw [← Complex.ofReal_mul,Complex.exp_ofReal_mul_I_re]
  linarith only [show 1-(u*x)^2/2 ≤ Real.cos (u*x) from Real.one_sub_sq_div_two_le_cos]

lemma shift (z : ℂ) (d : ℝ) (hz : 0 ≤ z.re) (hd : 0 ≤ d) :
    ‖z - (d : ℂ)‖^2 ≤ ‖z‖^2 + d^2 := by
  rw [← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,
    Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im]
  nlinarith only [mul_nonneg hd hz]

theorem quadratic_distance (hP : StandardizedLaw P) (hu : 0 ≤ u) :
    ‖marginalCharFun P u - (exp (-u^2/2) : ℂ)‖^2 ≤
      (ρ P * u^3/6)^2 + (u^4/8)^2 := by
  let z := marginalCharFun P u - (1 - (u : ℂ)^2/2)
  let d := exp (-u^2/2) - (1-u^2/2)
  have hz : 0 ≤ z.re := by
    rw [show z = marginalCharFun P u - ((1-u^2/2 : ℝ) : ℂ) by unfold z; push_cast; rfl,
      Complex.sub_re,Complex.ofReal_re]
    exact sub_nonneg.mpr (real_lower hP u)
  have hh := exp_neg_sub_one_sub_bounds (show 0 ≤ u^2/2 by positivity)
  have hd : 0 ≤ d := by unfold d; rw [neg_div]; exact hh.1
  have hd' : d ≤ u^4/8 := by unfold d; rw [neg_div];linarith only [hh.2]
  have he : marginalCharFun P u - (exp (-u^2/2) : ℂ) = z - d := by
    unfold z d
    push_cast
    ring
  rw [he]
  have hc : ‖z‖ ≤ ρ P*u^3/6 := by
    have hh' := hP.norm_marginalCharFun_sub_quadratic_le u
    rw [abs_of_nonneg hu] at hh'
    exact hh'
  exact (shift z d hz hd).trans (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hc 2)
    (pow_le_pow_left₀ hd hd' 2))

end Zolotarev.Span
