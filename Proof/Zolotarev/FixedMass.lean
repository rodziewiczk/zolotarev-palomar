module

public import Proof.Zolotarev.FixedPredict

@[expose] public section

/-! The two masses of the literal cut are bounded away from zero. -/

noncomputable section
namespace Zolotarev.Match

open Set MeasureTheory

def upperSet : Set ℝ := Ioi (-(1/4:ℝ))

lemma measurable_upperSet : MeasurableSet upperSet := measurableSet_Ioi

namespace Near

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] (h : Near μ)
include h

theorem mass_cost :
    0.68*(p μ-μ.real upperSet) ≤ p μ*excess μ ∧
    μ.real upperSet-p μ ≤ 2.4*excess μ := by
  let f := upperSet.indicator (fun _ => (1:ℝ))
  have hi : Integrable f μ := (integrable_const _).indicator measurable_upperSet
  have hj := h.toStandard.int_loss
  have hk := h.toStandard.int_label
  have hm : (∫ x, f x ∂μ) = μ.real upperSet := by
    simpa [f] using (integral_indicator_const (μ := μ) (1:ℝ) measurable_upperSet)
  have hc := (hi.sub hk)
  have hu := integral_mono hc (hj.const_mul 2.4) (by
    intro x
    change f x - label μ x ≤ 2.4*loss μ x
    by_cases hx : x ∈ upperSet
    · rw [show f x = 1 from indicator_of_mem hx _]
      exact (h.upper (le_of_lt (show -(1/4:ℝ) < x from hx))).2.1
    · rw [show f x = 0 from indicator_of_notMem hx _]
      linarith [(h.lower (le_of_not_gt hx)).1,h.toStandard.loss_nonneg x])
  have hl := integral_mono ((hk.sub hi).const_mul 0.68) (hj.const_mul (p μ)) (by
    intro x
    change 0.68*(label μ x-f x) ≤ p μ*loss μ x
    by_cases hx : x ∈ upperSet
    · rw [show f x = 1 from indicator_of_mem hx _]
      linarith [(h.upper (le_of_lt (show -(1/4:ℝ) < x from hx))).1,
        mul_nonneg h.toStandard.p_pos.le (h.toStandard.loss_nonneg x)]
    · rw [show f x = 0 from indicator_of_notMem hx _,sub_zero]
      exact (h.lower (le_of_not_gt hx)).2.1)
  simp only [Pi.sub_apply,integral_const_mul,integral_sub hi hk,integral_sub hk hi,
    hm,h.toStandard.label_eq,h.toStandard.loss_eq] at hu hl
  exact ⟨hl,hu⟩

theorem mass (he : 7*excess μ ≤ 0.11) :
    μ.real upperSet ∈ Icc (0.408:ℝ) 0.51 := by
  obtain ⟨hl,hu⟩ := h.mass_cost
  exact ⟨by linarith [h.range.1,mul_le_mul_of_nonneg_left he h.toStandard.p_pos.le],
    by linarith [h.range.2]⟩

end Near
end Zolotarev.Match
