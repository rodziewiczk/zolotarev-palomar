module

public import Proof.Zolotarev.FixedMoments

@[expose] public section

/-! Exact expansions on the rays and simple bounds in the localized range. -/

noncomputable section
namespace Zolotarev.Match

open MeasureTheory Set Real

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {x : ℝ}

namespace Standard
variable (h : Standard μ)
include h

omit h [IsProbabilityMeasure μ] in
lemma loss_positive (hx : 0 ≤ x) :
    loss μ x = (x-a μ)^2*x + B μ/2*(1-b μ*x)^2 := by
  simp only [loss,up,down,max_eq_left hx,max_eq_right (neg_nonpos.mpr hx),abs_of_nonneg hx]
  ring

lemma loss_negative (hx : x ≤ 0) :
    loss μ x = (x+b μ)^2*(-x) + B μ/2*(1+a μ*x)^2 := by
  simp only [loss,up,down,max_eq_right hx,max_eq_left (neg_nonneg.mpr hx),abs_of_nonpos hx]
  linear_combination x*h.slope

lemma label_positive (hx : 0 ≤ x) :
    1-label μ x = q μ*(1-b μ*x)^2 := by
  simp only [label,up,down,max_eq_left hx,max_eq_right (neg_nonpos.mpr hx)]
  linear_combination -h.p_add_q + 2*x*h.qb - x^2*h.qb_sq

lemma label_negative (hx : x ≤ 0) :
    label μ x = p μ*(1+a μ*x)^2 := by
  simp only [label,up,down,max_eq_right hx,max_eq_left (neg_nonneg.mpr hx)]
  linear_combination -2*x*h.pa - x^2*h.pa_sq

lemma loss_nonneg (x : ℝ) : 0 ≤ loss μ x := by
  have hh : 0 ≤ B μ := zero_le_one.trans h.B_ge_one
  rcases le_total 0 x with hx|hx
  · rw [loss_positive hx]; positivity
  · rw [h.loss_negative hx]
    have hn := neg_nonneg.mpr hx
    positivity

end Standard

structure Near (μ : Measure ℝ) : Prop extends Standard μ where
  range : p μ ∈ Icc (0.41865:ℝ) 0.471

namespace Near

variable (h : Near μ)
include h

lemma b_sq : 0.72 ≤ b μ^2 := by
  apply le_of_mul_le_mul_left _ h.toStandard.q_pos
  rw [h.toStandard.qb_sq]
  linarith [h.range.1,h.toStandard.p_add_q]

lemma a_sq : 1.12 ≤ a μ^2 := by
  apply le_of_mul_le_mul_left _ h.toStandard.p_pos
  rw [h.toStandard.pa_sq]
  linarith [h.range.2,h.toStandard.p_add_q]

lemma a_high : a μ ≤ 1.1785 := by
  have ha : a μ^2 ≤ (1.1785:ℝ)^2 := by
    apply le_of_mul_le_mul_left _ h.toStandard.p_pos
    rw [h.toStandard.pa_sq]
    linarith [h.range.1,h.toStandard.p_add_q]
  exact le_of_sq_le_sq ha (by norm_num)

lemma a_low : 1 ≤ a μ := le_of_sq_le_sq (by linarith [h.a_sq]) h.toStandard.a_pos.le

end Near
end Zolotarev.Match
