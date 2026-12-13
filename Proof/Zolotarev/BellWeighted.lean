module

public import Proof.Zolotarev.BellBasic

@[expose] public section

/-!
Taylor comparison for a noise independent of the starting point.
The multiplier may have either sign and may depend measurably on the
starting point. In the cut it will be the signed switch indicator.
-/

noncomputable section
namespace Zolotarev.Cut

open Real Set MeasureTheory ProbabilityTheory

variable {F : ℝ → ℝ} {r v m u R S : ℝ} {Ω : Type*}
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {a b : Ω → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]

variable {e : ℝ → ℝ}

omit [IsProbabilityMeasure μ] in
lemma int_weight {f : Ω → ℝ} (ha : Measurable a) (he : Measurable e)
    (hb : ∀ x, ‖e x‖ ≤ 1) (hi : Integrable f μ) :
    Integrable (fun ω => e (a ω)*f ω) μ :=
  hi.bdd_mul (he.comp ha).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun _ => hb _))

lemma Bell.weighted_point (hf : Bell F) (hv : 0 < v) (r x y w : ℝ) :
    w*(smooth F r v (x+y)-smooth F r v x) ≤
      w*gradient r v x*y+(w*curve r v x*y^2)/2+|w| * |y|^3/6 := by
  have hh : w*bellError F r v x y ≤ |w| * (|y|^3/6) :=
    (le_abs_self _).trans ((abs_mul _ _).le.trans
      (mul_le_mul_of_nonneg_left (hf.error_abs hv r x y) (abs_nonneg _)))
  unfold bellError remain at hh
  linarith

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
lemma noise_moment (hν : Noise ν) (hb : MeasurePreserving b μ ν) :
    (∫ ω, b ω ∂μ)=0 ∧ (∫ ω, b ω^2 ∂μ)=second ν ∧ (∫ ω, |b ω|^3 ∂μ)=cube ν := by
  refine ⟨(integral_preserved hb measurable_id).trans hν.center,
    integral_preserved hb (measurable_id.pow_const 2),?_⟩
  exact integral_preserved hb (show Measurable (fun u : ℝ => |u|^3) by fun_prop)

lemma int_delta (hf : Bell F) (ha : Integrable a μ) (ham : Measurable a)
    (hb : Integrable b μ) (he : Measurable e) (hw : ∀ x, ‖e x‖ ≤ 1) (hv : 0 < v) (r : ℝ) :
    Integrable (fun ω => e (a ω)*(smooth F r v (a ω+b ω)-smooth F r v (a ω))) μ :=
  int_weight ham he hw ((hf.int_smooth (ha.add hb) hv r).sub (hf.int_smooth ha hv r))

theorem Bell.weighted (hf : Bell F) (ha : Integrable a μ) (ham : Measurable a)
    (hν : Noise ν) (hb : MeasurePreserving b μ ν) (hab : IndepFun a b μ)
    (he : Measurable e) (hw : ∀ x, ‖e x‖ ≤ 1) (hv : 0 < v) (r : ℝ) :
    (∫ ω, e (a ω)*(smooth F r v (a ω+b ω)-smooth F r v (a ω)) ∂μ) ≤
      (∫ ω, e (a ω)*curve r v (a ω) ∂μ)*second ν/2+
        (∫ ω, |e (a ω)| ∂μ)*cube ν/6 := by
  have hi := int_weight ham he hw (int_gradient ha hv r)
  have hj := int_weight ham he hw (int_curve ha hv r)
  have hk : Integrable (fun ω => |e (a ω)|) μ :=
    (integrable_const 1).mono' (continuous_abs.measurable.comp
      (he.comp ham)).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => by
        simpa [Real.norm_eq_abs] using hw (a ω))
  have hl : Integrable b μ := hb.integrable_comp_of_integrable hν.int_id
  have hm : Integrable (fun ω => b ω^2) μ := hb.integrable_comp_of_integrable hν.int_sq
  have hn : Integrable (fun ω => |b ω|^3) μ := hb.integrable_comp_of_integrable hν.third
  have h₀ : IndepFun (fun ω => e (a ω)*gradient r v (a ω)) b μ :=
    hab.comp (he.mul (continuous_gradient _ _).measurable) measurable_id
  have h₁ : IndepFun (fun ω => e (a ω)*curve r v (a ω)) (fun ω => b ω^2) μ :=
    hab.comp (he.mul (continuous_curve _ _).measurable) (measurable_id.pow_const 2)
  have h₂ : IndepFun (fun ω => |e (a ω)|) (fun ω => |b ω|^3) μ :=
    hab.comp (continuous_abs.measurable.comp he)
      (show Measurable (fun u : ℝ => |u|^3) by fun_prop)
  have h₃ := h₀.integrable_mul hi hl
  have h₄ := h₁.integrable_mul hj hm
  have h₅ := h₂.integrable_mul hk hn
  have hh := integral_mono (int_delta hf ha ham hl he hw hv r)
    ((h₃.add (h₄.div_const 2)).add (h₅.div_const 6))
    (fun ω => hf.weighted_point hv r (a ω) (b ω) (e (a ω)))
  have h₆ := h₀.integral_mul_eq_mul_integral hi.aestronglyMeasurable hl.aestronglyMeasurable
  have h₇ := h₁.integral_mul_eq_mul_integral hj.aestronglyMeasurable hm.aestronglyMeasurable
  have h₈ := h₂.integral_mul_eq_mul_integral hk.aestronglyMeasurable hn.aestronglyMeasurable
  obtain ⟨hz,hs,hc⟩ := noise_moment hν hb
  have hi' := integral_add (h₃.add (h₄.div_const 2)) (h₅.div_const 6)
  have hj' := integral_add h₃ (h₄.div_const 2)
  simp only [Pi.add_apply,Pi.mul_apply] at hh h₆ h₇ h₈ hi' hj'
  rw [hi',hj',integral_div,integral_div,h₆,h₇,h₈,hz,hs,hc,
    mul_zero,zero_add] at hh
  exact hh

end Zolotarev.Cut
