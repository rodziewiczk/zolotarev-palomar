module

public import Proof.ProjectVector
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

@[expose] public section

/-! Exact polar form of the centered Bernoulli generating function. -/
noncomputable section
namespace Zolotarev.Projection
open Real Set
variable {v y p z : ℝ}

def factor (v y : ℝ) := 1-2*v*(1-cos y)
def damping (v y : ℝ) := -log (factor v y)/(2*v)-y^2/2
def phase (d y : ℝ) := arctan (d*tan (y/2))-d*y/2

lemma half_angle (hy : y ∈ Icc (0:ℝ) 2) : 0 < cos (y/2) :=
  cos_pos_of_mem_Ioo ⟨by linarith [hy.1,pi_pos],by linarith [hy.2,pi_gt_three]⟩

lemma factor_eq (he : v = p*(1-p)) (y : ℝ) :
    factor v y = cos (y/2)^2 + (1-2*p)^2*sin (y/2)^2 := by
  have hh : cos y = 2*cos (y/2)^2-1 := by
    simpa only [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] using cos_two_mul (y/2)
  rw [factor,he,hh]
  linear_combination -(1-2*p)^2*sin_sq_add_cos_sq (y/2)

lemma factor_pos (hv : v ≤ 1/4) (hy : y ∈ Icc (0:ℝ) 2) : 0 < factor v y := by
  have hh := factor_eq (p := 1/2) (v := 1/4) (by norm_num) y
  unfold factor at *
  linarith only [hh,sq_pos_of_pos (half_angle hy),
    mul_le_mul_of_nonneg_right hv (sub_nonneg.mpr (cos_le_one y))]

lemma deriv_damping (hv : v ∈ Icc (0.13:ℝ) (1/4)) (hy : y ∈ Icc (0:ℝ) 2) :
    HasDerivAt (damping v) (sin y / factor v y - y) y := by
  have hh : HasDerivAt (factor v) (-(2*v)*sin y) y := by
    unfold factor
    convert (((Real.hasDerivAt_cos y).const_sub 1).const_mul (2*v)).const_sub 1 using 1
    ring
  have hv' : 0 < v := by linarith [hv.1]
  have ht := factor_pos hv.2 hy
  convert (((hh.log ht.ne').neg.div_const (2*v)).sub ((hasDerivAt_pow 2 y).div_const 2)) using 1
  · rfl
  norm_num
  field_simp

lemma deriv_phase (he : v = p*(1-p)) (hy : y ∈ Icc (0:ℝ) 2) :
    HasDerivAt (phase (1-2*p)) ((1-2*p)*v*(1-cos y)/factor v y) y := by
  have hc := half_angle hy
  have ht : 0 < factor v y := factor_pos (by rw [he];nlinarith only [sq_nonneg (p-1/2)]) hy
  have hh := ((hasDerivAt_id' y).div_const 2)
  have he' : (1+((1-2*p)*tan (y/2))^2)*cos (y/2)^2 = factor v y := by
    rw [factor_eq he,tan_eq_sin_div_cos]
    field_simp
  have hu := ((Real.hasDerivAt_tan hc.ne').comp y hh).const_mul (1-2*p)
  convert (hu.arctan.sub (((hasDerivAt_id' y).const_mul (1-2*p)).div_const 2)) using 1
  · rfl
  simp only [Function.comp_apply]
  have ha : 1+((1-2*p)*tan (y/2))^2 = factor v y / cos (y/2)^2 :=
    (eq_div_iff (by positivity)).mpr he'
  rw [ha]
  field_simp
  unfold factor
  ring

end Zolotarev.Projection
