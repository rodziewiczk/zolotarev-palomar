module

public import Proof.SchulzLimit

@[expose] public section

/-! Any polynomial multiple of the moving binomial jump disappears at
the far endpoint. We use powers to avoid a change of integration variable. -/
noncomputable section
namespace Zolotarev.Schulz
open Real Set BerryEsseen Bridge
namespace Jump
variable (j : Jump) {p x y : ℝ}
open ProbabilityTheory Filter
open scoped Topology

lemma even_lim (k : ℕ) :
    Tendsto (fun p => j.mass p*(j.t p^2)^k) (𝓝[<] (1:ℝ)) (𝓝 0) := by
  have hm := j.mp
  have he : Tendsto (fun p => j.m*j.t p^2/2) (𝓝[<] (1:ℝ)) atTop :=
    (((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp j.t_lim).const_mul_atTop hm).atTop_div_const (by norm_num)
  have hg := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp he).const_mul
    (j.mass j.s*(2/j.m)^k)
  rw [mul_zero] at hg
  refine hg.congr' ?_
  filter_upwards [j.near_one] with p hp
  simp only [Function.comp_apply,j.mass_eq (Ioo_subset_Ico_self hp)]
  rw [show j.m*j.t p^2/2 = j.m/2*j.t p^2 by ring,mul_pow]
  rw [show (2/j.m)^k = ((j.m/2)^k)⁻¹ by rw [← inv_pow,inv_div]]
  field_simp

lemma linear_lim :
    Tendsto (fun p => j.mass p*j.t p) (𝓝[<] (1:ℝ)) (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (j.even_lim 1) ?_ ?_
  · filter_upwards [j.near_one] with p hp
    exact (mul_pos (j.mass_pos (j.inside (Ioo_subset_Ico_self hp))) (j.tp hp)).le
  filter_upwards [j.near_one,j.t_lim.eventually (eventually_ge_atTop 1)] with p hp ht
  apply mul_le_mul_of_nonneg_left _ (j.mass_pos (j.inside (Ioo_subset_Ico_self hp))).le
  rw [pow_one]
  nlinarith only [ht]

lemma residual_lim {f : ℝ → ℝ}
    (hf : Tendsto (fun p => j.mass p*f (j.t p)) (𝓝[<] (1:ℝ)) (𝓝 0)) :
    Tendsto (j.residual f) (𝓝[<] (1:ℝ)) (𝓝 0) := by
  have he := (j.cdf_cont.continuousAt (x := 1)).continuousWithinAt (s := Iio 1) |>.tendsto
  rw [j.cdf_one] at he
  unfold residual
  simpa only [zero_sub,neg_zero] using ((he.sub j.normal_lim).sub hf)

lemma residual_cont {f : ℝ → ℝ} (hf : Continuous f) (hp : p ∈ Ico j.s 1) :
    ContinuousAt (j.residual f) p := by
  have ht := j.t_cont (j.inside hp)
  have hq : ContinuousAt j.normal p :=
    (hasDerivAt_gaussianCDF _).continuousAt.comp (ht.const_mul (-√j.m))
  have hm : Continuous j.mass := by unfold mass bernoulliSumMass;fun_prop
  exact (j.cdf_cont.continuousAt.sub hq).sub (hm.continuousAt.mul (hf.continuousAt.comp ht))

end Jump
end Zolotarev.Schulz
