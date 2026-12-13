module

public import Proof.Zolotarev.BellShift

@[expose] public section

/-!
Regularity, Lipschitz bounds and integrability of the smoothed step.
The primitive can be any antiderivative of the normal density in
the indicated units. No boundedness of the primitive is assumed.
-/

noncomputable section
namespace Zolotarev.Cut

open Real Set MeasureTheory ProbabilityTheory

variable {F : ℝ → ℝ} {r v m u R S : ℝ} {Ω : Type*}
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {a b : Ω → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]


lemma gradient_le (hv : 0 < v) (r x : ℝ) : ‖gradient r v x‖ ≤ v := by
  obtain ⟨hl,hu⟩ := damping_mem hv (x-r)
  rw [gradient,Real.norm_eq_abs,abs_mul,abs_neg,abs_of_pos hv,abs_of_nonneg hl]
  exact mul_le_of_le_one_right hv.le hu

lemma continuous_gradient (r v : ℝ) : Continuous (gradient r v) := by
  unfold gradient damping
  fun_prop

lemma continuous_curve (r v : ℝ) : Continuous (curve r v) := by
  unfold curve damping
  fun_prop

lemma curve_le (hv : 0 < v) (r x : ℝ) : ‖curve r v x‖ ≤ |x-r| := by
  obtain ⟨hl,hu⟩ := damping_mem hv (x-r)
  rw [curve,Real.norm_eq_abs,abs_mul,abs_of_nonneg hl]
  exact mul_le_of_le_one_right (abs_nonneg _) hu

lemma int_gradient (ha : Integrable a μ) (hv : 0 < v) (r : ℝ) :
    Integrable (fun ω => gradient r v (a ω)) μ :=
  (integrable_const v).mono' ((continuous_gradient _ _).comp_aestronglyMeasurable
    ha.aestronglyMeasurable) (Filter.Eventually.of_forall (fun _ => gradient_le hv _ _))

lemma int_curve (ha : Integrable a μ) (hv : 0 < v) (r : ℝ) :
    Integrable (fun ω => curve r v (a ω)) μ :=
  (ha.sub (integrable_const r)).abs.mono'
    ((continuous_curve _ _).comp_aestronglyMeasurable ha.aestronglyMeasurable)
    (Filter.Eventually.of_forall (fun _ => curve_le hv _ _))

namespace Bell
variable (hf : Bell F)
include hf

lemma lip (x y : ℝ) : |F x-F y| ≤ |x-y| := by
  have hh (z : ℝ) : ‖exp (-(z^2/2))‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    exact exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  simpa only [Real.norm_eq_abs,one_mul] using
    (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ => (hf z).hasDerivWithinAt) (fun z _ => hh z) (mem_univ y) (mem_univ x)

lemma smooth_lip (hv : 0 < v) (r x y : ℝ) :
    |smooth F r v x-smooth F r v y| ≤ v*|x-y| := by
  simpa only [Real.norm_eq_abs] using
    (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ => ((hf.triple hv r).first z).hasDerivWithinAt)
      (fun z _ => gradient_le hv r z) (mem_univ y) (mem_univ x)

lemma cont_smooth (r v : ℝ) : Continuous (smooth F r v) := by
  have hh := hf.continuous
  unfold smooth
  fun_prop

lemma int_smooth (ha : Integrable a μ) (hv : 0 < v) (r : ℝ) :
    Integrable (fun ω => smooth F r v (a ω)) μ := by
  refine ((ha.abs.const_mul v).add (integrable_const |smooth F r v 0|)).mono'
    ((hf.cont_smooth _ _).comp_aestronglyMeasurable ha.aestronglyMeasurable) ?_
  refine Filter.Eventually.of_forall (fun ω => ?_)
  rw [Real.norm_eq_abs]
  have he := hf.smooth_lip hv r (a ω) 0
  rw [sub_zero] at he
  exact sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans he)

end Bell
end Zolotarev.Cut
