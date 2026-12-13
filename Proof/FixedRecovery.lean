module

public import Proof.FixedVariance
public import Proof.CountBridge

@[expose] public section

/-! Reconstruction, support and third moment at the fixed threshold. -/

noncomputable section
namespace Zolotarev.SplitAt

open MeasureTheory Set Real BerryEsseen BerryEsseen.Mixture Match Cut

open Bridge

namespace Valid

variable {z : ℝ} {P : ProbabilityMeasure ℝ} (h : Valid z P)
include h

theorem rescaled : Rescaled P (left z P) (right z P) (prob z P) (width z P) := by
  have he := affine_marginal_partition P (ray z) (measurable_ray z) (center P (ray z)ᶜ)
    (gap z P) h.gap_pos.ne'
  rw [show center P (ray z)ᶜ+gap z P = center P (ray z) by unfold gap; ring] at he
  have hu : (prob z P).toNNReal = P (ray z) := by simp [prob]
  have hl : (1-prob z P).toNNReal = P (ray z)ᶜ := by rw [← compl z P]; simp
  rw [Rescaled,mixture,hu,hl,left,right,noise,noise,← he,Measure.map_map
    (by fun_prop) (by fun_prop),h.root]
  have hg := h.gap_pos.ne'
  have hh : (fun x => (x-prob z P)/(gap z P)⁻¹) ∘
      (fun x => (x-center P (ray z)ᶜ)/gap z P) = id := by
    funext x
    simp only [Function.comp_apply,id_eq,h.low_center,div_inv_eq_mul,sub_mul,div_mul_cancel₀ _ hg]
    ring
  rw [hh,Measure.map_id]

lemma lower_support : ∀ᵐ x ∂left z P, x ≤ prob z P-√(width z P)*z := by
  unfold left noise partitionNoise
  apply (ae_map_iff (by fun_prop) measurableSet_Iic).2
  filter_upwards [inside (measurable_ray z).compl h.left_ne] with x hx
  have hx' : x ≤ -z := le_of_not_gt hx
  rw [div_le_iff₀ h.gap_pos,h.low_center,h.root]
  have he := inv_mul_cancel₀ h.gap_pos.ne'
  linarith only [congrArg (fun t : ℝ => z*t) he,hx']

lemma upper_support : ∀ᵐ x ∂right z P, prob z P-√(width z P)*z ≤ 1+x := by
  unfold right noise partitionNoise
  apply (ae_map_iff (by fun_prop) (measurableSet_le measurable_const
    (measurable_const.add measurable_id))).2
  filter_upwards [inside (measurable_ray z) h.right_ne] with x hx
  have hx' : -z < x := hx
  simp only [Pi.add_apply, id_eq]
  rw [← sub_le_iff_le_add',le_div_iff₀ h.gap_pos,h.high_center,h.root]
  have he := inv_mul_cancel₀ h.gap_pos.ne'
  linarith only [congrArg (fun t : ℝ => z*t) he,hx']

lemma low_third :
    gap z P^3*displaced (left z P) (prob z P) (-1) =
      ∫ x, |x|^3 ∂(partitionComponent P (ray z)ᶜ : Measure ℝ) := by
  rw [← partitionNoise_reconstruct_abs_cube P _ (center P (ray z)ᶜ) _ h.gap_pos.ne',
    displaced,← integral_const_mul]
  congr 1
  funext u
  rw [show center P (ray z)ᶜ+gap z P*u = -(gap z P*(prob z P+(-1)*u)) by rw [h.low_center]; ring,
    abs_neg,abs_mul,abs_of_pos h.gap_pos,mul_pow]

lemma high_third :
    gap z P^3*displaced (right z P) (1-prob z P) 1 =
      ∫ x, |x|^3 ∂(partitionComponent P (ray z) : Measure ℝ) := by
  rw [← partitionNoise_reconstruct_abs_cube P _ (center P (ray z)) _ h.gap_pos.ne',
    displaced,← integral_const_mul]
  congr 1
  funext u
  rw [show center P (ray z)+gap z P*u = gap z P*((1-prob z P)+1*u) by rw [h.high_center]; ring,
    abs_mul,abs_of_pos h.gap_pos,mul_pow]

theorem third :
    massThird (left z P) (right z P) (prob z P) = scales (width z P)*thirdAbsoluteMoment P := by
  have he := integral_marginal_partition P (ray z) (measurable_ray z) h.law.integrable_abs_cube
  rw [compl,← h.low_third,← h.high_third] at he
  change _ + prob z P * _ = thirdAbsoluteMoment P at he
  rw [scales,h.root,inv_pow,← he,massThird]
  have hg := h.gap_pos.ne'
  field_simp

end Valid
end Zolotarev.SplitAt
