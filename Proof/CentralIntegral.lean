module

public import Proof.CentralExterior

@[expose] public section

/-! The global error bound integrates by an elementary antiderivative.
Its numerical coefficient is deliberately coarse. -/
noncomputable section
namespace Zolotarev.Central
open MeasureTheory Set Real Filter BerryEsseen Match Phase Frequency Bridge Seven.Comparison
open scoped Topology

def antiderivative (u : ℝ) := -(16*u^4+1184*u^2+38048)*wide u

lemma majorant_nn {u : ℝ} (hu : 0 < u) : 0 ≤ majorant u := by
  unfold majorant wide
  positivity

lemma anti_deriv (u : ℝ) : HasDerivAt antiderivative (majorant u) u := by
  have he := (((hasDerivAt_id' u).pow 2).neg.div_const 32).exp
  have hh := ((((hasDerivAt_id' u).pow 4).const_mul 16).add
    (((hasDerivAt_id' u).pow 2).const_mul 1184)).add_const 38048
  unfold antiderivative majorant wide
  convert hh.neg.mul he using 1
  norm_num
  ring

lemma anti_limit : Tendsto antiderivative atTop (𝓝 0) := by
  have hu : Tendsto (fun u : ℝ => u^2/32) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).atTop_div_const (by norm_num)
  have he (j : ℕ) := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).comp hu
  have hh := (((he 2).const_mul (16*32^2)).add ((he 1).const_mul (1184*32))).add
    ((he 0).const_mul 38048)
  apply (show Tendsto _ _ (𝓝 (0:ℝ)) from (by
    simpa only [mul_zero,add_zero,neg_zero] using hh.neg)).congr'
  filter_upwards with u
  simp only [Function.comp_apply,antiderivative,wide,neg_div]
  ring

lemma majorant_int : IntegrableOn majorant (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun u _ => anti_deriv u) (fun _ hu => majorant_nn hu)
    anti_limit

theorem majorant_total : (∫ u in Ioi (0:ℝ), majorant u) = 38048 := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun u _ => anti_deriv u) majorant_int anti_limit]
  norm_num [antiderivative,wide]

variable {P : ProbabilityMeasure ℝ} {n : ℕ}

theorem pointwise (hP : StandardizedLaw P) (hn : 4 ≤ n) (x : ℝ) {u : ℝ} (hu : 0 < u) :
    remainder P n x u ≤ ratio P n * majorant u := by
  have hm := standard_iff.mp hP
  have hn' : 0 < n := by omega
  apply max_le _ (mul_nonneg (ratio_pos hm hn').le (majorant_nn hu))
  by_cases hs : step P n*u ∈ half
  · exact interior hP hn x hu hs
  · exact exterior hm hn' x hu hs

theorem remainder_total (hP : StandardizedLaw P) (hn : 4 ≤ n) (x : ℝ) :
    (∫ u in Ioi (0:ℝ), remainder P n x u) ≤ ratio P n * 38048 := by
  rw [← majorant_total,← integral_const_mul]
  exact setIntegral_mono_on (remainder_int (standard_iff.mp hP) (by omega) x)
    (majorant_int.const_mul _) measurableSet_Ioi (fun _ hu => pointwise hP hn x hu)

end Zolotarev.Central
