module

public import Proof.Zolotarev.BellScale
public import Proof.Zolotarev.BellWeighted

@[expose] public section

/-!
Condition on one fresh noise variable, using independence to integrate
the signed remainder against the law of the existing shift.
-/

noncomputable section
namespace Zolotarev.Cut

open Real Set MeasureTheory ProbabilityTheory

variable {F : ℝ → ℝ} {r v m u R S : ℝ} {Ω : Type*}
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {a b : Ω → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]

variable {w : ℝ}

def reduced (ν : Measure ℝ) := (above ν-(2/5)*below ν)/6

namespace Bell

variable (hf : Bell F)
include hf

theorem independent_error (ha : Measurable a) (hν : Noise ν)
    (hb : MeasurePreserving b μ ν) (hab : IndepFun a b μ) (hw : 0 < w)
    {f : ℝ → ℝ} (hi : Integrable f ν)
    (hu : ∀ᵐ u ∂ν, attenuate v w * (∫ ω, bellError F r w (a ω) u ∂μ) ≤ f u) :
    attenuate v w * (∫ ω, bellError F r w (a ω) (b ω) ∂μ) ≤ ∫ u, f u ∂ν := by
  let G (z : ℝ × ℝ) := bellError F r w z.1 z.2
  have he := integral_map (μ := μ) (f := G) (ha.prodMk hb.measurable).aemeasurable
    (hf.cont_error r w).measurable.aestronglyMeasurable
  rw [hab.map_prod_eq_prod_map_map ha.aemeasurable hb.aemeasurable,hb.map_eq] at he
  have hj : Integrable G ((μ.map a).prod ν) := by
    refine ((hν.third.div_const 6).comp_snd (μ.map a)).mono'
      (hf.cont_error _ _).measurable.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun z => ?_))
    rw [Real.norm_eq_abs]
    exact hf.error_abs hw _ _ _
  rw [integral_prod_symm G hj] at he
  change attenuate v w * (∫ ω, G (a ω,b ω) ∂μ) ≤ _
  rw [← he,← integral_const_mul]
  apply integral_mono_ae (hj.integral_prod_right.const_mul _) hi
  filter_upwards [hu] with u hu'
  change attenuate v w*(∫ x, G (x,u) ∂μ.map a) ≤ f u
  rw [integral_map (f := fun x => G (x,u)) ha.aemeasurable
    (((hf.cont_error r w).comp (continuous_id.prodMk (continuous_const (y := u)))).measurable.aestronglyMeasurable)]
  exact hu'

lemma absolute_mean (ha : Measurable a) (hv : 0 < v) (hw : v ≤ w) (r u : ℝ) :
    attenuate v w * (∫ ω, bellError F r w (a ω) u ∂μ) ≤ |u|^3/6 := by
  have hi := hf.int_error ha (hv.trans_le hw) r u (μ := μ)
  have he : (∫ ω, bellError F r w (a ω) u ∂μ) ≤ |u|^3/6 := by
    simpa using integral_mono hi (integrable_const (|u|^3/6))
      (fun ω => (le_abs_self _).trans (hf.error_abs (hv.trans_le hw) r (a ω) u))
  exact (mul_le_mul_of_nonneg_left he (attenuate_mem hv hw).1).trans
    (mul_le_of_le_one_left (by positivity) (attenuate_mem hv hw).2)

theorem upper_error (ha : Measurable a) (hi : MemLp a 2 μ) (hc : (∫ ω, a ω ∂μ)=0)
    (hs : (∫ ω, a ω^2 ∂μ)+(w-v) ≤ S)
    (hν : Noise ν) (hb : MeasurePreserving b μ ν) (hab : IndepFun a b μ)
    (hm : 0 < m) (hv : m^2 ≤ v) (hw : v ≤ w) (hr : r ∈ Icc (-R) (max 0 (R-1))) (hR : 2/5 ≤ R)
    (hl : ∀ᵐ u ∂ν, -1 ≤ u) (hgain : 2/5 ≤ 1-3*(R^2+S)/(2*m^2)) :
    attenuate v w * (∫ ω, bellError F r w (a ω) (b ω) ∂μ) ≤ reduced ν := by
  have hv' : 0 < v := lt_of_lt_of_le (by positivity) hv
  have hj : Integrable (fun u => (Match.up u^3-(2/5)*Match.down u^3)/6) ν :=
    (hν.int_above.sub (hν.int_below.const_mul _)).div_const _
  unfold reduced above below
  rw [← integral_const_mul (2/5:ℝ),← integral_sub hν.int_above (hν.int_below.const_mul _),
    ← integral_div]
  refine hf.independent_error ha hν hb hab (hv'.trans_le hw) hj ?_
  filter_upwards [hl] with u hu
  rcases le_total 0 u with hz|hz
  · simpa [Match.up,Match.down,max_eq_left hz,max_eq_right (neg_nonpos.mpr hz),abs_of_nonneg hz]
      using hf.absolute_mean (μ := μ) ha hv' hw r u
  · have hh := hf.attenuated_neg ha hi hc hs hm hv hw hr hR
      (show -u ∈ Icc (0:ℝ) 1 from ⟨neg_nonneg.mpr hz,by linarith⟩) hgain
    rw [neg_neg] at hh
    simp only [Match.up,Match.down,max_eq_right hz,max_eq_left (neg_nonneg.mpr hz)]
    linarith

end Bell
end Zolotarev.Cut
