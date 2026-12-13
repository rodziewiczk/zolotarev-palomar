module

public import Proof.SevenBands

@[expose] public section

/-!
Integrability after the cancellation at zero and the reflection of
the second band. Neither fact requires a numerical hypothesis.
-/

noncomputable section
namespace Zolotarev.Seven.Comparison

open MeasureTheory Match Phase Frequency Set Real BerryEsseen

variable (k : ℕ)
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {D H t lam s : ℝ}

def half : Set ℝ := Ioo 0 (1/2)
def hiHalf : Set ℝ := Ioo (1/2) 1

lemma k_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Ioo (0:ℝ) 1, s * ‖prawitzKernelK2 s‖ ≤ C := by
  obtain ⟨B,hb,h⟩ := exists_norm_prawitzKernelK2_sub_I_div_bound_on_Ioo
  refine ⟨B + 1/π,by positivity,?_⟩
  intro u hu
  have hp := hu.1
  have he := (norm_sub_norm_le _ _).trans (h u hu)
  rw [norm_div,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by positivity)] at he
  have hh : u * (1/(π*u)) = 1/π := by field_simp
  linarith [mul_le_mul_of_nonneg_left he hp.le, mul_le_mul_of_nonneg_right hu.2.le hb]

lemma k_int : IntegrableOn (fun s => s * ‖prawitzKernelK2 s‖) half := by
  obtain ⟨C,hC,h⟩ := k_bound
  have hi : IntegrableOn (fun _ : ℝ => C) half := by unfold half; exact integrableOn_const (by simp)
  refine hi.mono' (measurable_id.mul measurable_prawitzKernelK2.norm).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (show MeasurableSet half from measurableSet_Ioo)] with s hs
  have hs₀ := hs.1
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact h s ⟨hs₀,by linarith [hs.2]⟩

lemma v_int (D : ℝ) (tight : Bool) : IntegrableOn (vDensity k D tight) half := by
  let f (s : ℝ) := (sampleSize k:ℝ)/12 * (2*π/D)^3*s^2 *
    ((√(radial D (2*π*s) tight)) ^ (k+2) + (√(chord D (2*π*s))) ^ (k+2))
  have hc : Continuous f := by
    cases tight <;> simp only [f,radial,Bool.false_eq_true,ite_true,ite_false,chord] <;> fun_prop
  have he : vDensity k D tight = fun s => (s*‖prawitzKernelK2 s‖)*f s := by
    funext s
    unfold f vDensity
    ring
  rw [he]
  exact k_int.mul_continuousOn_of_subset hc.continuousOn measurableSet_Ioo isCompact_Icc
    Ioo_subset_Icc_self

lemma a_nonneg (hs : s ∈ half) : 0 ≤ aProfile s := by
  unfold aProfile
  split
  next _ => exact mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one _))
  next h =>
    apply mul_nonneg (sq_nonneg _)
    nlinarith [Real.pi_pos,Real.pi_lt_d2,hs.2]

lemma a_int (D : ℝ) : IntegrableOn (aDensity k D) half := by
  obtain ⟨C,hC,h⟩ := k_bound
  have hi : IntegrableOn (fun _ : ℝ => 2*C) half := by unfold half; exact integrableOn_const (by simp)
  have ha : Measurable aProfile :=
    Measurable.ite (measurableSet_le measurable_id measurable_const) (by fun_prop) (by fun_prop)
  have hm : Measurable (aDensity k D) := by
    unfold aDensity
    have hh := measurable_prawitzKernelK2
    fun_prop
  refine hi.mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (show MeasurableSet half from measurableSet_Ioo)] with s hs
  have hh := h (1-s) ⟨by linarith [hs.2],by linarith [hs.1]⟩
  have hu : √(1 - aProfile s / D^2) ≤ 1 :=
    sqrt_le_iff.mpr ⟨by norm_num,by linarith [div_nonneg (a_nonneg hs) (sq_nonneg D)]⟩
  rw [aDensity,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  apply (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (sqrt_nonneg _) hu)).trans
  linarith [mul_le_mul_of_nonneg_right hs.2.le (norm_nonneg (prawitzKernelK2 (1-s)))]

lemma reflect_int {f : ℝ → ℝ} (hf : IntegrableOn f hiHalf) :
    IntegrableOn (fun s => f (1-s)) half := by
  rw [hiHalf,← integrableOn_Ioc_iff_integrableOn_Ioo,
    ← intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)] at hf
  have ht := (hf.comp_sub_left 1).symm
  rw [sub_self,show (1:ℝ)-1/2=1/2 by ring,
    intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num),
    integrableOn_Ioc_iff_integrableOn_Ioo] at ht
  exact ht

lemma reflect_integral (f : ℝ → ℝ) :
    (∫ s in hiHalf, f s) = ∫ s in half, f (1-s) := by
  rw [hiHalf,half,← integral_Ioc_eq_integral_Ioo,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num),← intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_comp_sub_left f 1]
  norm_num

end Zolotarev.Seven.Comparison
