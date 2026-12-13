module

public import Proof.Zolotarev.FixedRays

@[expose] public section

/-!
Pointwise comparison of the two squared prediction errors to the
nonnegative moment loss. The boundary point may be put on either side.
-/

noncomputable section
namespace Zolotarev.Match.Near

open MeasureTheory Set Real

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {x : ℝ} (h : Near μ)
include h

lemma negative_form (hx : x ≤ 0) :
    loss μ x = (x+b μ)^2*(-x+B μ/2*a μ^2) := by
  rw [h.toStandard.loss_negative hx,
    show 1+a μ*x=a μ*(x+b μ) by linarith [h.toStandard.ab_one]]
  ring

lemma lower (hx : x ≤ -(1/4:ℝ)) :
    0 ≤ label μ x ∧ 0.68*label μ x ≤ p μ*loss μ x ∧
    0.81*(x+b μ)^2 ≤ loss μ x := by
  have hn : x ≤ 0 := by linarith
  rw [h.toStandard.label_negative hn]
  have hp := h.toStandard.p_pos
  have hb := h.toStandard.B_ge_one
  refine ⟨by positivity,?_,?_⟩
  · rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ hp.le
    rw [h.toStandard.loss_negative hn]
    have he : b μ^2*(1+a μ*x)^2 = (x+b μ)^2 := by
      rw [← mul_pow, show b μ*(1+a μ*x)=x+b μ by
        linear_combination x*h.toStandard.ab_one]
    have hu := mul_le_mul_of_nonneg_right h.b_sq (sq_nonneg (1+a μ*x))
    rw [he] at hu
    linarith only [hu,mul_le_mul_of_nonneg_right hb (sq_nonneg (1+a μ*x)),
      mul_le_mul_of_nonneg_right hx (sq_nonneg (x+b μ))]
  · rw [h.negative_form hn,mul_comm (0.81:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    linarith [mul_le_mul hb h.a_sq (by norm_num) (by linarith)]

lemma reassigned (hl : -(1/4:ℝ) ≤ x) (hu : x ≤ 0) :
    0.338 ≤ loss μ x ∧ 0 ≤ 1-label μ x ∧ 1-label μ x ≤ 0.8 := by
  have ha := h.a_high
  have hv := h.a_low
  have hi : 0.705375+(x+1/4) ≤ 1+a μ*x := by
    linarith [mul_nonneg (sub_nonneg.mpr hv) (show 0 ≤ x+1/4 by linarith)]
  have hj : 1+a μ*x ≤ 1 := by nlinarith
  have hs : (0.705375:ℝ)^2 ≤ (1+a μ*x)^2 := by nlinarith
  have ht : (1+a μ*x)^2 ≤ 1 := by nlinarith
  refine ⟨?_,?_⟩
  · rw [h.toStandard.loss_negative hu]
    have he : b μ^2*(1+a μ*x)^2 = (x+b μ)^2 := by
      rw [← mul_pow,show b μ*(1+a μ*x)=x+b μ by
        linear_combination x*h.toStandard.ab_one]
    have hk := mul_le_mul h.b_sq hs (by norm_num) (by linarith [h.b_sq])
    rw [he] at hk
    have hm : (0.705375:ℝ)^2 + 2*0.705375*(x+1/4) ≤ (1+a μ*x)^2 := by
      nlinarith [sq_nonneg (1+a μ*x-0.705375)]
    linarith only [hl,hm,mul_le_mul_of_nonneg_right hk (neg_nonneg.mpr hu),
      mul_le_mul_of_nonneg_right h.toStandard.B_ge_one (sq_nonneg (1+a μ*x))]
  · rw [h.toStandard.label_negative hu]
    constructor
    · linarith [mul_le_mul h.range.2 ht (sq_nonneg _) (by norm_num)]
    · linarith [mul_le_mul h.range.1 hs (by norm_num) h.toStandard.p_pos.le]

lemma upper (hx : -(1/4:ℝ) ≤ x) :
    0 ≤ 1-label μ x ∧ 1-label μ x ≤ 2.4*loss μ x ∧
    (x-a μ)^2 ≤ 6.04*loss μ x := by
  rcases le_total x 0 with hn|hn
  · obtain ⟨he,h₀,h₁⟩ := h.reassigned hx hn
    refine ⟨h₀,by linarith,?_⟩
    have ha := h.a_high
    have hl := h.a_low
    nlinarith [mul_nonneg (show 0 ≤ a μ-x by linarith)
      (show 0 ≤ 1.4285-(a μ-x) by linarith)]
  · rw [h.toStandard.label_positive hn]
    have hq := h.toStandard.q_pos
    have hc : (1-b μ*x)^2 ≤ 2*loss μ x := by
      rw [Standard.loss_positive hn]
      linarith only [mul_nonneg (sq_nonneg (x-a μ)) hn,
        mul_le_mul_of_nonneg_right h.toStandard.B_ge_one (sq_nonneg (1-b μ*x))]
    refine ⟨by positivity,?_,?_⟩
    · linarith only [hc,h.toStandard.loss_nonneg x,mul_le_mul_of_nonneg_right
        (show q μ ≤ 1 by linarith [h.toStandard.p_add_q,h.range.1]) (sq_nonneg (1-b μ*x))]
    · have he : b μ^2*(x-a μ)^2 = (1-b μ*x)^2 := by
        rw [← mul_pow,show b μ*(x-a μ) = -(1-b μ*x) by
          linear_combination -h.toStandard.ab_one,neg_sq]
      linarith only [he,hc,mul_le_mul_of_nonneg_right h.b_sq (sq_nonneg (x-a μ)),
        h.toStandard.loss_nonneg x]

end Zolotarev.Match.Near
