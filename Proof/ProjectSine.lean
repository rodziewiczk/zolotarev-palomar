module

public import Proof.CentralLeading

@[expose] public section

/-! A single derivative supplies the sine transform of (2u+u³) times a Gaussian. -/
noncomputable section
namespace Zolotarev.Projection
open MeasureTheory ProbabilityTheory Filter Set Real BerryEsseen Bridge Central
open scoped Topology

def oddWave (x u : ℝ) := (2*u+u^3)*sin (u*x)*exp (-u^2/2)
def prim (x u : ℝ) := (4+u^2)*sin (u*x)*exp (-u^2/2)

lemma odd_int (x : ℝ) : IntegrableOn (oddWave x) (Ioi 0) := by
  have hi := gaussian_moment 1 (by norm_num : (0:ℝ)<1/2)
  have hj := gaussian_moment 3 (by norm_num : (0:ℝ)<1/2)
  apply ((hi.const_mul 2).add hj).mono'
    (show Continuous (oddWave x) by unfold oddWave;fun_prop).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
  have hp : 0 < u := hu
  simp only [oddWave,Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _),pow_one,Pi.add_apply,
    abs_of_pos (by positivity : 0 < 2*u+u^3)]
  rw [show -(1/2:ℝ)*u^2 = -u^2/2 by ring]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (by positivity : 0 ≤ 2*u+u^3) (abs_sin_le_one (u*x)))
    (exp_pos _).le).trans_eq (by ring)

lemma prim_deriv (x u : ℝ) :
    HasDerivAt (prim x) (4*x*wave0 x u+x*wave2 x u-oddWave x u) u := by
  have ht := (hasDerivAt_id' u).mul_const x
  have hu := ((hasDerivAt_id' u).pow 2)
  have he := (hu.neg.div_const 2).exp
  unfold prim wave2 wave0 oddWave
  convert (((hu.const_add 4).mul ht.sin).mul he) using 1
  norm_num
  ring

lemma prim_limit (x : ℝ) : Tendsto (prim x) atTop (𝓝 0) := by
  have hl : Tendsto (fun u : ℝ => (4+u^2)*exp (-u)) atTop (𝓝 0) := by
    simpa [add_mul] using (((tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).const_mul 4).add
      (tendsto_pow_mul_exp_neg_atTop_nhds_zero 2))
  apply squeeze_zero_norm' _ hl
  filter_upwards [eventually_ge_atTop (2:ℝ)] with u hu
  rw [prim,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (exp_pos _),
    abs_of_pos (by positivity : 0 < 4+u^2)]
  exact mul_le_mul (mul_le_of_le_one_right (by positivity) (abs_sin_le_one (u*x)))
    (exp_le_exp.mpr (by nlinarith)) (exp_pos _).le (by positivity)

theorem odd_transform (x : ℝ) :
    (∫ u in Ioi (0:ℝ), oddWave x u) = x*(5-x^2)*(π*gaussianPDFReal 0 1 x) := by
  have h0 := (wave0_int x).const_mul (4*x)
  have h2 := (wave2_int x).const_mul x
  have hh := integral_Ioi_of_hasDerivAt_of_tendsto'
    (f := prim x) (f' := fun u => 4*x*wave0 x u+x*wave2 x u-oddWave x u)
    (fun u _ => prim_deriv x u) ((h0.add h2).sub (odd_int x)) (prim_limit x)
  have hi : IntegrableOn (fun u => 4*x*wave0 x u+x*wave2 x u) (Ioi 0) := h0.add h2
  rw [integral_sub hi (odd_int x),integral_add h0 h2,
    integral_const_mul,integral_const_mul,second_transform,
    show (∫ u in Ioi (0:ℝ), wave0 x u) = _ from integral_Ioi_cos_mul_exp_neg_sq_div_two x,
    show prim x 0 = 0 by simp [prim]] at hh
  linarith only [hh]

end Zolotarev.Projection
