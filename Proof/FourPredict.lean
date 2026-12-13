module

public import Proof.Zolotarev.Scale
public import Proof.PairCost

@[expose] public section

/-! Pointwise penalties at the fixed threshold −0.42. -/

noncomputable section
namespace Zolotarev.Four

open MeasureTheory Set Real Match

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {x : ℝ}

structure Zone (μ : Measure ℝ) : Prop extends Standard μ where
  range : p μ ∈ Icc (0.3565:ℝ) 0.362

namespace Zone

variable (h : Zone μ)
include h

lemma b_sq : 0.553 ≤ b μ^2 := by
  apply le_of_mul_le_mul_left _ h.toStandard.q_pos
  rw [h.toStandard.qb_sq]
  linarith [h.range.1,h.toStandard.p_add_q]

lemma a_sq : 1.76 ≤ a μ^2 := by
  apply le_of_mul_le_mul_left _ h.toStandard.p_pos
  rw [h.toStandard.pa_sq]
  linarith [h.range.2,h.toStandard.p_add_q]

lemma a_high : a μ ≤ 1.344 := by
  have ha : a μ^2 ≤ (1.344:ℝ)^2 := by
    apply le_of_mul_le_mul_left _ h.toStandard.p_pos
    rw [h.toStandard.pa_sq]
    linarith [h.range.1,h.toStandard.p_add_q]
  exact le_of_sq_le_sq ha (by norm_num)

lemma a_low : 1 ≤ a μ := le_of_sq_le_sq (by linarith [h.a_sq]) h.toStandard.a_pos.le

lemma binary_floor : 1.11 ≤ B μ := by
  have hr : r μ ≤ 0.481 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [h.toStandard.r_sq,show q μ=1-p μ by linarith [h.toStandard.p_add_q]]
    nlinarith [h.range.1,h.range.2]
  apply le_of_mul_le_mul_right _ h.toStandard.r_pos
  rw [Frequency.binary_identity h.toStandard,show q μ=1-p μ by linarith [h.toStandard.p_add_q]]
  nlinarith [h.range.2]

lemma negative_form (hx : x ≤ 0) :
    loss μ x = (x+b μ)^2*(-x+B μ/2*a μ^2) := by
  rw [h.toStandard.loss_negative hx,
    show 1+a μ*x=a μ*(x+b μ) by linarith [h.toStandard.ab_one]]
  ring

lemma lower (hx : x ≤ -(0.42:ℝ)) :
    0 ≤ label μ x ∧ 0.787*label μ x ≤ p μ*loss μ x ∧
    1.395*(x+b μ)^2 ≤ loss μ x := by
  have hn : x ≤ 0 := by linarith
  rw [h.toStandard.label_negative hn]
  have hp := h.toStandard.p_pos
  have hb := h.binary_floor
  refine ⟨by positivity,?_,?_⟩
  · rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ hp.le
    rw [h.toStandard.loss_negative hn]
    have he : b μ^2*(1+a μ*x)^2 = (x+b μ)^2 := by
      rw [← mul_pow, show b μ*(1+a μ*x)=x+b μ by
        linear_combination x*h.toStandard.ab_one]
    have hu := mul_le_mul_of_nonneg_right h.b_sq (sq_nonneg (1+a μ*x))
    rw [he] at hu
    linarith only [hu,sq_nonneg (1+a μ*x),mul_le_mul_of_nonneg_right hb (sq_nonneg (1+a μ*x)),
      mul_le_mul_of_nonneg_right hx (sq_nonneg (x+b μ))]
  · rw [h.negative_form hn,mul_comm (1.395:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    linarith [mul_le_mul hb h.a_sq (by norm_num) (by linarith)]

lemma reassigned (hl : -(0.42:ℝ) ≤ x) (hu : x ≤ 0) :
    0.149 ≤ loss μ x ∧ 0.638 ≤ 1-label μ x ∧ 1-label μ x ≤ 0.933 := by
  have ha := h.a_high
  have hv := h.a_low
  have hi : 0.43552+(x+0.42) ≤ 1+a μ*x := by
    linarith [mul_nonneg (sub_nonneg.mpr hv) (show 0 ≤ x+0.42 by linarith)]
  have hj : 1+a μ*x ≤ 1 := by nlinarith
  have hs : (0.43552:ℝ)^2 ≤ (1+a μ*x)^2 := by nlinarith
  have ht : (1+a μ*x)^2 ≤ 1 := by nlinarith
  refine ⟨?_,?_⟩
  · rw [h.toStandard.loss_negative hu]
    have he : b μ^2*(1+a μ*x)^2 = (x+b μ)^2 := by
      rw [← mul_pow,show b μ*(1+a μ*x)=x+b μ by
        linear_combination x*h.toStandard.ab_one]
    have hk := mul_le_mul h.b_sq hs (by norm_num) (by linarith [h.b_sq])
    rw [he] at hk
    have hm : (0.43552:ℝ)^2 + 2*0.43552*(x+0.42) ≤ (1+a μ*x)^2 := by
      nlinarith [sq_nonneg (1+a μ*x-0.43552)]
    linarith only [hl,hm,mul_le_mul_of_nonneg_right hk (neg_nonneg.mpr hu),
      mul_le_mul_of_nonneg_right h.binary_floor (sq_nonneg (1+a μ*x))]
  · rw [h.toStandard.label_negative hu]
    constructor
    · linarith [mul_le_mul h.range.2 ht (sq_nonneg _) (by norm_num)]
    · linarith [mul_le_mul h.range.1 hs (by norm_num) h.toStandard.p_pos.le]

lemma upper (hx : -0.42 ≤ x) :
    0 ≤ 1-label μ x ∧ 1-label μ x ≤ 6.3*loss μ x ∧
    (x-a μ)^2 ≤ 21*loss μ x ∧
    (x-a μ)^2 ≤ 4*loss μ x + 4*(1-label μ x) := by
  rcases le_total x 0 with hn|hn
  · obtain ⟨he,h₀,h₁⟩ := h.reassigned hx hn
    have ha := h.a_high
    have hl := h.a_low
    have hd : (x-a μ)^2 ≤ (1.764:ℝ)^2 := by
      nlinarith [mul_nonneg (show 0 ≤ a μ-x by linarith)
        (show 0 ≤ 1.764-(a μ-x) by linarith)]
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · rw [h.toStandard.label_positive hn]
    have hq := h.toStandard.q_pos
    have hc : (1-b μ*x)^2 ≤ 2*loss μ x := by
      rw [Standard.loss_positive hn]
      linarith only [mul_nonneg (sq_nonneg (x-a μ)) hn,
        mul_le_mul_of_nonneg_right h.toStandard.B_ge_one (sq_nonneg (1-b μ*x))]
    have he : b μ^2*(x-a μ)^2 = (1-b μ*x)^2 := by
      rw [← mul_pow,show b μ*(x-a μ) = -(1-b μ*x) by
        linear_combination -h.toStandard.ab_one,neg_sq]
    have hd : (x-a μ)^2 ≤ 4*loss μ x := by
      linarith only [he,hc,mul_le_mul_of_nonneg_right h.b_sq (sq_nonneg (x-a μ)),
        h.toStandard.loss_nonneg x]
    have hv := mul_nonneg hq.le (sq_nonneg (1-b μ*x))
    refine ⟨hv,?_,by linarith [h.toStandard.loss_nonneg x],by linarith⟩
    linarith only [hc,h.toStandard.loss_nonneg x,mul_le_mul_of_nonneg_right
      (show q μ ≤ 1 by linarith [h.toStandard.p_add_q,h.range.1]) (sq_nonneg (1-b μ*x))]

theorem costs : Short.PairCost μ 0.42 0.787 6.3 1.395 21 := by
  refine ⟨h.toStandard,by norm_num,by norm_num,by norm_num,?_,fun {_} hx => h.upper hx⟩
  intro x hx
  obtain ⟨hl,ha,hb⟩ := h.lower hx
  have hh := h.toStandard.loss_nonneg x
  have hd := mul_le_mul_of_nonneg_right h.range.2 hh
  exact ⟨hl,ha,hb,by linarith only [hb,hh],by linarith only [ha,hb,hh,hd]⟩

end Zone
end Zolotarev.Four
