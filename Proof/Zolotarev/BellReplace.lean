module

public import Proof.Zolotarev.BellAverage

@[expose] public section

/-!
One replacement. The mixed column will require a common variance
payment before application of the heat comparison, so the two
calculations are kept separate here.
-/

noncomputable section
namespace Zolotarev.Cut

open Real Set MeasureTheory ProbabilityTheory

variable {F : ℝ → ℝ} {r v m u R S : ℝ} {Ω : Type*}
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {a b : Ω → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]

variable {w t : ℝ}

namespace Bell
variable (hf : Bell F)
include hf

lemma int_heat (ha : Integrable a μ) (hw : 0 < w) (r v : ℝ) :
    Integrable (fun ω => heat F r v w (a ω)) μ := by
  simp_rw [heat_eq hw]
  exact (hf.int_smooth ha hw r).const_mul _

lemma taylor_mean (hi : Integrable a μ)
    (hν : Noise ν) (hb : MeasurePreserving b μ ν) (hab : IndepFun a b μ)
    (hw : 0 < w) (r : ℝ) :
    (∫ ω, smooth F r w (a ω+b ω) ∂μ) =
      (∫ ω, smooth F r w (a ω) ∂μ)+(∫ ω, curve r w (a ω) ∂μ)*second ν/2+
        (∫ ω, bellError F r w (a ω) (b ω) ∂μ) := by
  have hg := int_gradient hi hw r
  have hc := int_curve hi hw r
  have hj : Integrable b μ := hb.integrable_comp_of_integrable hν.int_id
  have hk : Integrable (fun ω => b ω^2) μ := hb.integrable_comp_of_integrable hν.int_sq
  have h₀ : IndepFun (fun ω => gradient r w (a ω)) b μ :=
    hab.comp (continuous_gradient _ _).measurable measurable_id
  have h₁ : IndepFun (fun ω => curve r w (a ω)) (fun ω => b ω^2) μ :=
    hab.comp (continuous_curve _ _).measurable (measurable_id.pow_const 2)
  have he := h₀.integral_fun_mul_eq_mul_integral hg.aestronglyMeasurable hj.aestronglyMeasurable
  have hl := h₁.integral_fun_mul_eq_mul_integral hc.aestronglyMeasurable hk.aestronglyMeasurable
  have h₂ : Integrable (fun ω => smooth F r w (a ω+b ω)-smooth F r w (a ω)) μ :=
    (hf.int_smooth (hi.add hj) hw r).sub (hf.int_smooth hi hw r)
  have h₃ : Integrable (fun ω => gradient r w (a ω)*b ω) μ := h₀.integrable_mul hg hj
  have h₄ : Integrable (fun ω => curve r w (a ω)*b ω^2) μ := h₁.integrable_mul hc hk
  have h₅ : Integrable (fun ω => smooth F r w (a ω+b ω)-smooth F r w (a ω)-
      gradient r w (a ω)*b ω) μ := h₂.sub h₃
  obtain ⟨hz,hs,_⟩ := noise_moment hν hb
  have hi' : Integrable (fun ω => a ω + b ω) μ := hi.add hj
  unfold bellError remain
  rw [integral_sub h₅ (h₄.div_const _),integral_sub h₂ h₃,
    integral_sub (hf.int_smooth hi' hw r) (hf.int_smooth hi hw r),
    integral_div,he,hl,hz,hs]
  ring

lemma taylor_heat (hi : Integrable a μ)
    (hν : Noise ν) (hb : MeasurePreserving b μ ν) (hab : IndepFun a b μ)
    (hw : 0 < w) (r v : ℝ) :
    (∫ ω, heat F r v w (a ω+b ω) ∂μ) =
      (∫ ω, heat F r v w (a ω) ∂μ) +
      attenuate v w*(∫ ω, curve r w (a ω) ∂μ)*second ν/2+
      attenuate v w*(∫ ω, bellError F r w (a ω) (b ω) ∂μ) := by
  simp_rw [heat_eq hw,integral_const_mul]
  rw [hf.taylor_mean hi hν hb hab hw]
  ring

lemma mean_heat_change (hi : Integrable a μ) (hm : 0 < m) (hv : m^2 ≤ v)
    (hw : v ≤ w) (ht : 0 ≤ t) (r : ℝ) :
    (∫ ω, heat F r v w (a ω) ∂μ) + attenuate v w*(∫ ω, curve r w (a ω) ∂μ)*t/2 ≤
      (∫ ω, heat F r v (w+t) (a ω) ∂μ) + t^2/(5*m) := by
  have hw' : 0 < w := lt_of_lt_of_le (by positivity) (hv.trans hw)
  have hj := hf.int_heat hi hw' r v
  have hk := hf.int_heat hi (add_pos_of_pos_of_nonneg hw' ht) r v
  have hc := int_curve hi hw' r
  have hl := (((hc.const_mul (attenuate v w)).mul_const t).div_const 2)
  have hh := integral_mono (hj.add hl) (hk.add (integrable_const (t^2/(5*m))))
    (fun ω => hf.heat_change r (a ω) hm hv hw ht)
  simp only [Pi.add_apply] at hh
  rw [integral_add hj hl,integral_add hk (integrable_const _),
    integral_div,integral_mul_const,integral_const_mul,integral_const,probReal_univ,one_smul] at hh
  exact hh

end Bell
end Zolotarev.Cut
