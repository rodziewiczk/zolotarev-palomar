module

public import Proof.TailPoint

@[expose] public section

/-! Closed-form integrals for both terms of the exterior bound. -/
noncomputable section
namespace Zolotarev.Projection
open Real Set
variable {v y p z : ℝ}
open Seven.Comparison BerryEsseen
open Seven.Direct (gen phaseAt)
variable {u s w : ℝ} {n : ℕ}
open Filter MeasureTheory
open scoped Topology

def tailPrimitive (w u : ℝ) := -((0.21+w*(4+u^2)/24)*exp (-u^2/2))

lemma tail_deriv (w u : ℝ) : HasDerivAt (tailPrimitive w) (bellTail w u) u := by
  have hh := (hasDerivAt_id' u).pow 2
  have he := (hh.neg.div_const 2).exp
  unfold tailPrimitive bellTail
  convert (((((hh.const_add 4).const_mul w).div_const 24).const_add 0.21).mul he).neg using 1
  norm_num
  ring

lemma tail_limit (w : ℝ) : Tendsto (tailPrimitive w) atTop (𝓝 0) := by
  have hu : Tendsto (fun u : ℝ => u^2/2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).atTop_div_const (by norm_num)
  have he (j : ℕ) := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).comp hu
  have hh := ((he 1).const_mul (w/12)).add ((he 0).const_mul (0.21+w/6))
  apply (show Tendsto _ _ (𝓝 (0:ℝ)) from (by
    simpa only [mul_zero,add_zero,neg_zero] using hh.neg)).congr'
  filter_upwards with u
  simp only [Function.comp_apply,tailPrimitive,neg_div]
  ring

lemma bell_integral (hw : 0 ≤ w) {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (bellTail w) (Ioi a) ∧
    (∫ u in Ioi a, bellTail w u) = (0.21+w*(4+a^2)/24)*exp (-a^2/2) := by
  have hi : IntegrableOn (bellTail w) (Ioi a) := by
    refine integrableOn_Ioi_deriv_of_nonneg' (fun u _ => tail_deriv w u) ?_ (tail_limit w)
    intro u hu
    have := ha.trans (mem_Ioi.mp hu).le
    unfold bellTail
    positivity
  refine ⟨hi,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun u _ => tail_deriv w u) hi (tail_limit w)]
  simp [tailPrimitive]

lemma flat_integral (n : ℕ) (v : ℝ) :
    IntegrableOn (flatTail n v) (Ioi (2*radius n v)) ∧
    (∫ u in Ioi (2*radius n v), flatTail n v u) = (π-2)*radius n v*(2*rim n v) := by
  have hh : MeasurableSet (cutoff n v) := measurableSet_Ioc
  have hc : IntegrableOn (fun _ : ℝ => 2*rim n v) (cutoff n v) := by
    unfold cutoff
    exact integrableOn_const (by simp)
  have hi : Integrable (flatTail n v) := hc.integrable_indicator hh
  refine ⟨hi.integrableOn,?_⟩
  have he : 2*radius n v ≤ π*radius n v :=
    mul_le_mul_of_nonneg_right (by linarith [pi_gt_three]) (sqrt_nonneg _)
  unfold flatTail
  rw [setIntegral_indicator hh,inter_eq_self_of_subset_right (show cutoff n v ⊆ Ioi (2*radius n v)
    from fun _ h => h.1),cutoff,setIntegral_const,Real.volume_real_Ioc_of_le he,smul_eq_mul]
  ring

end Zolotarev.Projection
