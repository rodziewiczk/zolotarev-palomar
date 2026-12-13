module

public import Proof.SevenDifferentiate

@[expose] public section

/-!
Integration by parts removes the threshold from the derivative bound.
Only the real part enters, so the endpoint contribution at zero vanishes.
-/

noncomputable section
namespace Zolotarev.Seven.Comparison

open MeasureTheory Match Phase Frequency Set Real BerryEsseen

variable (k : ℕ)
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {D H t lam s : ℝ}

open Filter
open scoped Topology

def primitive (μ : Measure ℝ) (H D s : ℝ) := (weighted s * osc k μ H (s/D)).re
def productPart (μ : Measure ℝ) (H D s : ℝ) := (slopeK s * osc k μ H (s/D)).re

lemma primitive_deriv (hm : Standard μ) (H : ℝ) (hd : 1 < D) (hs : s ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (primitive k μ H D) (productPart k μ H D s - D*rawSlope k μ H D s) s := by
  have hp : 0 < D := by linarith
  have hu : HasDerivAt (fun x : ℝ => x/D) (1/D) s := (hasDerivAt_id' s).div_const D
  have hv := re_deriv ((weighted_deriv hs).mul ((osc_deriv k hm H _).scomp s hu))
  convert hv using 1
  · rfl
  unfold productPart rawSlope
  simp only [Function.comp_apply,Complex.real_smul,Complex.add_re,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im]
  field_simp
  ring

lemma primitive_zero (hm : Standard μ) (H D : ℝ) :
    Tendsto (primitive k μ H D) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let _ := hm.binary_prob
  have ho : Tendsto (fun s : ℝ => osc k μ H (s/D)) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun s : ℝ => osc k μ H (s/D)) :=
      (osc_smooth k hm H).continuous.comp (continuous_id.div_const D)
    simpa [osc_zero k] using hc.continuousWithinAt (x := 0) (s := Ioi (0:ℝ)) |>.tendsto
  have he := (Complex.continuous_re.tendsto _).comp (kernel_limit.mul ho)
  have hv : (Complex.I / (π:ℂ) * 1).re = 0 := by
    rw [mul_one,div_eq_mul_inv,← Complex.ofReal_inv]
    simp
  rw [hv] at he
  exact he

lemma slope_meas : Measurable slopeK := by
  unfold slopeK slopeIm cotGap
  fun_prop

lemma product_int (hm : Standard μ) (H D : ℝ) : IntegrableOn (productPart k μ H D) half := by
  let _ := hm.binary_prob
  have hi : IntegrableOn (fun _ : ℝ => (5:ℝ)) half := by
    unfold half
    exact integrableOn_const (by simp)
  have he : Measurable (productPart k μ H D) := by
    unfold productPart
    have hu := (osc_smooth k hm H).continuous.measurable
    exact Complex.continuous_re.measurable.comp (slope_meas.mul
      (hu.comp (measurable_id.div_const D)))
  refine hi.mono' he.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (show MeasurableSet half from measurableSet_Ioo)] with s hs
  rw [Real.norm_eq_abs,productPart]
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul,osc_norm]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
    (norm_charFun_le_one _))).trans (slope_bound hs)

theorem by_parts (hm : Standard μ) (H : ℝ) (hd : 1 < D) :
    D*(∫ s in half, rawSlope k μ H D s) =
      (∫ s in half, productPart k μ H D s) - primitive k μ H D (1/2) := by
  have h₁ := product_int k hm H D
  have h₂ := (differentiate k hm H hd).1.const_mul D
  let f (s : ℝ) := productPart k μ H D s - D*rawSlope k μ H D s
  have hi : IntervalIntegrable f volume 0 (1/2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num),
      integrableOn_Ioc_iff_integrableOn_Ioo]
    exact h₁.sub h₂
  have hu := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    (f := primitive k μ H D) (f' := f) (by norm_num : (0:ℝ) < 1/2)
    (fun s hs => primitive_deriv k hm H hd ⟨hs.1,by linarith [hs.2]⟩) hi
    (primitive_zero k hm H D)
    (primitive_deriv k hm H hd (by norm_num : (1/2:ℝ) ∈ Ioo (0:ℝ) 1)).continuousAt.continuousWithinAt.tendsto
  rw [intervalIntegral.integral_of_le (by norm_num),integral_Ioc_eq_integral_Ioo,sub_zero] at hu
  change (∫ s in half, productPart k μ H D s - D*rawSlope k μ H D s) = _ at hu
  rw [integral_sub h₁ h₂,integral_const_mul] at hu
  linarith

end Zolotarev.Seven.Comparison
