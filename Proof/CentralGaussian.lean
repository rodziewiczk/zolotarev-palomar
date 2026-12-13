module

public import Proof.CentralEnvelope
public import Proof.SevenKernel

@[expose] public section

/-! The two Gaussian moments needed for localization. The second follows
by integrating one total derivative, so the frequency is unrestricted. -/
noncomputable section
namespace Zolotarev.Central
open MeasureTheory ProbabilityTheory Filter Set Real BerryEsseen Cut
open scoped Topology

lemma gaussian_moment (j : ℕ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun u : ℝ => u^j * exp (-b * u^2)) (Ioi 0) := by
  simpa only [Real.rpow_natCast] using
    integrableOn_rpow_mul_exp_neg_mul_sq hb (s := (j:ℝ))
      (by linarith [Nat.cast_nonneg (α := ℝ) j])

def wave0 (x u : ℝ) := cos (u*x) * exp (-u^2/2)
def wave2 (x u : ℝ) := u^2 * wave0 x u
def primitive (x u : ℝ) := (u*cos (u*x)-x*sin (u*x)) * exp (-u^2/2)

lemma wave0_int (x : ℝ) : IntegrableOn (wave0 x) (Ioi 0) :=
  integrableOn_cos_mul_exp_neg_sq_div_two x

lemma wave2_int (x : ℝ) : IntegrableOn (wave2 x) (Ioi 0) := by
  apply (gaussian_moment 2 (by norm_num : (0:ℝ)<1/2)).mono'
    (show Continuous (wave2 x) by unfold wave2 wave0;fun_prop).aestronglyMeasurable
  filter_upwards with u
  simp only [wave2,wave0,Real.norm_eq_abs,abs_mul,abs_pow,abs_of_pos (exp_pos _),sq_abs]
  rw [show -(1/2:ℝ)*u^2 = -u^2/2 by ring]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (exp_pos _).le (abs_cos_le_one _))
    (sq_nonneg _)

lemma primitive_deriv (x u : ℝ) :
    HasDerivAt (primitive x) ((1-x^2)*wave0 x u - wave2 x u) u := by
  have ht := (hasDerivAt_id' u).mul_const x
  have he := (((hasDerivAt_id' u).pow 2).neg.div_const 2).exp
  unfold primitive wave2 wave0
  convert (((hasDerivAt_id' u).mul ht.cos).sub (ht.sin.const_mul x)).mul he using 1
  norm_num
  ring

lemma primitive_limit (x : ℝ) : Tendsto (primitive x) atTop (𝓝 0) := by
  have hl : Tendsto (fun u : ℝ => (1+|x|)*(u*exp (-u))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul (1+|x|)
  apply squeeze_zero_norm' _ hl
  filter_upwards [eventually_ge_atTop (2:ℝ)] with u hu
  have hu' : 0 ≤ u := by linarith
  have hh : |u*cos (u*x)-x*sin (u*x)| ≤ (1+|x|)*u := by
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg hu']
    nlinarith [mul_le_of_le_one_right hu' (abs_cos_le_one (u*x)),
      mul_le_of_le_one_right (abs_nonneg x) (abs_sin_le_one (u*x)),abs_nonneg x]
  rw [primitive,Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _),← mul_assoc]
  exact mul_le_mul hh (exp_le_exp.mpr (by nlinarith)) (exp_pos _).le (by positivity)

theorem second_transform (x : ℝ) :
    (∫ u in Ioi (0:ℝ), wave2 x u) = (1-x^2) * (π * gaussianPDFReal 0 1 x) := by
  have h0 := (wave0_int x).const_mul (1-x^2)
  have h2 := wave2_int x
  have hh := integral_Ioi_of_hasDerivAt_of_tendsto'
    (f := primitive x) (f' := fun u => (1-x^2)*wave0 x u - wave2 x u)
    (fun u _ => primitive_deriv x u) (h0.sub h2) (primitive_limit x)
  rw [integral_sub h0 h2,integral_const_mul,
    show (∫ u in Ioi (0:ℝ), wave0 x u) = _ from integral_Ioi_cos_mul_exp_neg_sq_div_two x,
    show primitive x 0 = 0 by simp [primitive]] at hh
  linarith

end Zolotarev.Central
