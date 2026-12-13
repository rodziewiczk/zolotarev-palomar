module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Proof.Zolotarev.BellFourth

@[expose] public section

/-!
Variation of the smoothing variance. The first derivative matches
half the spatial second derivative. The next derivative is bounded via
the elementary estimate on the fourth derivative of the primitive.
-/

noncomputable section
namespace Zolotarev.Cut

open Real Set

def arg (r x v : ℝ) := (r-x)/√v
def spread (F : ℝ → ℝ) (r x v : ℝ) := F (arg r x v)
def rate (r x v : ℝ) := -arg r x v*exp (-(arg r x v)^2/2)/(2*v)
def accel (r x v : ℝ) := -((arg r x v)^3-3*arg r x v)*exp (-(arg r x v)^2/2)/(4*v^2)

variable {v w m : ℝ} {F : ℝ → ℝ}

lemma arg_deriv (r x : ℝ) (hv : 0 < v) :
    HasDerivAt (arg r x) (-arg r x v/(2*v)) v := by
  have hh := sqrt_pos.mpr hv
  convert (hasDerivAt_const v (r-x)).div (hasDerivAt_sqrt hv.ne') hh.ne' using 1
  · rfl
  unfold arg
  field_simp
  rw [sq_sqrt hv.le]
  ring

lemma Bell.spread_deriv (hf : Bell F) (r x : ℝ) (hv : 0 < v) :
    HasDerivAt (spread F r x) (rate r x v) v := by
  convert (hf _).comp v (arg_deriv r x hv) using 1
  · rfl
  unfold rate
  rw [neg_div]
  ring

lemma rate_deriv (r x : ℝ) (hv : 0 < v) : HasDerivAt (rate r x) (accel r x v) v := by
  have hh := arg_deriv r x hv
  have he := ((hh.pow 2).neg.div_const 2).exp
  convert (hh.neg.mul he).div ((hasDerivAt_id' v).const_mul 2)
    (show 2*v ≠ 0 by positivity) using 1
  · rfl
  unfold accel
  simp only [Pi.neg_apply,Pi.pow_apply,Pi.mul_apply]
  field_simp
  ring

lemma rate_curve (r x : ℝ) (hv : 0 < v) :
    scales v * rate r x v = curve r v x/2 := by
  have hh := sqrt_pos.mpr hv
  have he : -(arg r x v)^2/2 = -((x-r)^2/(2*v)) := by
    rw [arg,div_pow,sq_sqrt hv.le,sub_sq_comm]
    ring
  rw [scales,rate,he,arg,curve,damping]
  field_simp
  rw [sq_sqrt hv.le]
  ring

theorem accel_bound (r x : ℝ) (hm : 0 < m) (hv : m^2 ≤ v) (hw : v ≤ w) :
    |scales v * accel r x w| ≤ 2/(5*m) := by
  have hv' : 0 < v := lt_of_lt_of_le (by positivity) hv
  have hw' := hv'.trans_le hw
  have hh : scales v*m ≤ w^2 := by
    calc
      _ ≤ scales v*√v := mul_le_mul_of_nonneg_left (le_sqrt_of_sq_le hv) (scale_nonneg _)
      _ = v^2 := by unfold scales; rw [← pow_succ,show (√v)^4 = ((√v)^2)^2 by ring,sq_sqrt hv'.le]
      _ ≤ _ := pow_le_pow_left₀ hv'.le hw 2
  rw [abs_mul,abs_of_nonneg (scale_nonneg _),accel,neg_mul,abs_div,abs_neg,
    abs_of_pos (by positivity : 0 < 4*w^2),neg_div]
  refine le_trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (fourth_bound _) (by positivity)) (scale_nonneg _)) ?_
  field_simp
  linarith

end Zolotarev.Cut
