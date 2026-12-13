module

public import Proof.SchulzResidual

@[expose] public section

/-! The right endpoint for comparison in the original probability
parameter. -/
noncomputable section
namespace Zolotarev.Schulz
open Real Set BerryEsseen Bridge
namespace Jump
variable (j : Jump) {p x y : ℝ}
open ProbabilityTheory Filter
open scoped Topology

lemma near_one : ∀ᶠ p in 𝓝[<] (1:ℝ), p ∈ Ioo j.s 1 :=
  (show ∀ᶠ p in 𝓝[<] (1:ℝ), j.s < p from
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds j.slt)).and
    (show ∀ᶠ p in 𝓝[<] (1:ℝ), p < 1 from self_mem_nhdsWithin)

lemma K_lim : Tendsto j.K (𝓝[<] (1:ℝ)) atTop := by
  have hp : Tendsto (fun p : ℝ => (1-p)/j.w) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have he : ContinuousAt (fun p : ℝ => (1-p)/j.w) 1 :=
        (continuousAt_const.sub continuousAt_id).div_const _
      simpa using (he.continuousWithinAt (s := Iio 1)).tendsto
    · filter_upwards [j.near_one] with p hp
      exact div_pos (sub_pos.mpr hp.2) j.wp
  have ht := tendsto_neg_atBot_atTop.comp (tendsto_log_nhdsGT_zero.comp hp)
  have he : ContinuousAt (fun p : ℝ => -j.s*log (p/j.s)) 1 :=
    continuousAt_const.mul ((continuousAt_id.div_const j.s).log (one_div_pos.mpr j.sp).ne')
  have hh := he.continuousWithinAt (s := Iio 1)
  have hg := Tendsto.add_atTop (show Tendsto _ _ _ from hh) (ht.const_mul_atTop j.wp)
  exact hg.congr' (Eventually.of_forall (fun p => by simp [K,sub_eq_add_neg]))

lemma t_lim : Tendsto j.t (𝓝[<] (1:ℝ)) atTop :=
  tendsto_sqrt_atTop.comp ((j.K_lim.const_mul_atTop (by norm_num : (0:ℝ) < 2)).atTop_div_const j.vp)

lemma cdf_cont : Continuous j.cdf := by
  unfold cdf bernoulliSumMass
  fun_prop

lemma cdf_one : j.cdf 1 = 0 := by
  unfold cdf
  apply Finset.sum_eq_zero
  intro i hi
  have he := Finset.mem_range.mp hi
  have hh := j.interior
  simp [bernoulliSumMass,zero_pow (show j.n-i ≠ 0 by omega)]

lemma normal_lim : Tendsto j.normal (𝓝[<] (1:ℝ)) (𝓝 0) := by
  have hh : Tendsto gaussianCDF atBot (𝓝 0) := by
    have he : gaussianCDF = ProbabilityTheory.cdf (gaussianReal 0 1) := by
      funext x
      exact (cdf_eq_real (gaussianReal 0 1) x).symm
    rw [he]
    exact tendsto_cdf_atBot _
  exact hh.comp (j.t_lim.const_mul_atTop_of_neg (neg_neg_of_pos (sqrt_pos.mpr j.mp)))

lemma mass_lim : Tendsto j.mass (𝓝[<] (1:ℝ)) (𝓝 0) := by
  have hh : Continuous j.mass := by unfold mass bernoulliSumMass;fun_prop
  have he := hh.continuousAt (x := 1) |>.continuousWithinAt (s := Iio 1)
  simpa only [mass,bernoulliSumMass,sub_self,zero_pow (Nat.sub_pos_of_lt j.interior).ne',mul_zero] using he.tendsto

end Jump
end Zolotarev.Schulz
