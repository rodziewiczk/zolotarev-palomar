module

public import Proof.SchulzSharp

@[expose] public section

/-! Elementary normal bounds for the outer jumps. -/
noncomputable section
namespace Zolotarev.Schulz
open Real Set BerryEsseen Bridge
open Filter MeasureTheory ProbabilityTheory
open scoped Topology

def tail (x : ℝ) := gaussianCDF (-x)
def density (x : ℝ) := exp (-(x^2/2))/normalScale

lemma cdf_mono : Monotone gaussianCDF := by
  intro x y h
  exact measureReal_mono (Iic_subset_Iic.mpr h)
lemma tail_nn (x : ℝ) : 0 ≤ tail x := measureReal_nonneg
lemma tail_zero : tail 0 = 1/2 := by
  have hh := gaussianCDF_neg 0
  rw [neg_zero] at hh
  rw [tail,neg_zero]
  linarith only [hh]
lemma tail_deriv (x : ℝ) : HasDerivAt tail (-density x) x := by
  convert (hasDerivAt_gaussianCDF (-x)).comp x (hasDerivAt_id' x).neg using 1
  · rfl
  · simp only [gaussianPDFReal_def,NNReal.coe_one,sub_zero,mul_one,neg_sq,density,normalScale]
    ring
lemma density_deriv (x : ℝ) : HasDerivAt density (-x*density x) x := by
  convert (((((hasDerivAt_id' x).pow 2).div_const 2).neg).exp.div_const normalScale) using 1
  · rfl
  · simp only [Pi.neg_apply,Pi.pow_apply,density]
    ring_nf
lemma tail_lim : Tendsto tail atTop (𝓝 0) := by
  have he : gaussianCDF = ProbabilityTheory.cdf (gaussianReal 0 1) := by
    funext x
    exact (cdf_eq_real (gaussianReal 0 1) x).symm
  unfold tail
  rw [he]
  exact (tendsto_cdf_atBot _).comp tendsto_neg_atTop_atBot
lemma density_lim : Tendsto density atTop (𝓝 0) := by
  have he : Tendsto (fun x : ℝ => -(x^2/2)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop
      (by decide : (2:ℕ) ≠ 0)).atTop_div_const (by norm_num))
  unfold density
  simpa only [zero_div,Function.comp_def] using (tendsto_exp_atBot.comp he).div_const normalScale

lemma density_pos (x : ℝ) : 0 < density x := div_pos (exp_pos _) normalScale_pos
lemma density_le (x : ℝ) : density x ≤ 2/5 := by
  rw [density,div_le_iff₀ normalScale_pos]
  linarith only [exp_le_one_iff.mpr (by linarith only [sq_nonneg x] : -(x^2/2) ≤ 0),
    normalScale_window.1]

lemma tail_line {t : ℝ} (ht : 0 ≤ t) : 1/2-2*t/5 ≤ tail t := by
  have he (x : ℝ) : HasDerivAt (fun y => tail y+2*y/5) (-density x+2/5) x := by
    convert (tail_deriv x).add (((hasDerivAt_id' x).const_mul 2).div_const 5) using 1
    ring
  have hm := monotone_of_deriv_nonneg (fun x => (he x).differentiableAt)
    (fun x => by rw [(he x).deriv];linarith only [density_le x])
  have hi := hm ht
  simp only [tail_zero] at hi
  linarith only [hi]

end Zolotarev.Schulz
