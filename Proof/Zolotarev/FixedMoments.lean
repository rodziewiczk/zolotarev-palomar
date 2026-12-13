module

public import Proof.Zolotarev.Characteristic

@[expose] public section

/-!
Two exact moment identities for the fixed cut. The first function integrates
to the moment excess, the second to the matched Bernoulli parameter.
-/

noncomputable section
namespace Zolotarev.Match

open MeasureTheory Set Real

def loss (μ : Measure ℝ) (x : ℝ) :=
  |x|^3 + (B μ*b μ^2/2-2*a μ)*up x^2 + (B μ*a μ^2/2-2*b μ)*down x^2 +
    (a μ^2-B μ*b μ)*x + B μ/2

def label (μ : Measure ℝ) (x : ℝ) :=
  p μ + 2*r μ*x - p μ*up x^2 + q μ*down x^2

namespace Standard

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] (h : Standard μ)
include h

lemma int_loss : Integrable (loss μ) μ :=
  (((h.third.add (h.int_up_sq.const_mul _)).add (h.int_down_sq.const_mul _)).add
    (h.int_id.const_mul _)).add (integrable_const _)

lemma int_label : Integrable (label μ) μ :=
  (((integrable_const _).add (h.int_id.const_mul _)).sub
    (h.int_up_sq.const_mul _)).add (h.int_down_sq.const_mul _)

lemma label_eq : (∫ x, label μ x ∂μ) = p μ := by
  have hi := (integrable_const (p μ) : Integrable _ μ).add (h.int_id.const_mul (2*r μ))
  unfold label
  rw [integral_add,integral_sub,integral_add (integrable_const _)
      (h.int_id.const_mul _),integral_const_mul,integral_const_mul,integral_const_mul,h.mean,
      integral_const,probReal_univ,one_smul]
  change p μ + 2*r μ*0 - p μ*q μ + q μ*p μ = p μ
  ring
  all_goals first | exact hi | exact hi.sub (h.int_up_sq.const_mul _) | exact h.int_up_sq.const_mul _ | exact h.int_down_sq.const_mul _

lemma aq_bp : a μ*q μ+b μ*p μ = B μ := by
  linear_combination h.third_binary - a μ * h.pa_sq - b μ * h.qb_sq

lemma loss_eq : (∫ x, loss μ x ∂μ) = excess μ := by
  have hi := h.third.add (h.int_up_sq.const_mul (B μ*b μ^2/2-2*a μ))
  have hj := hi.add (h.int_down_sq.const_mul (B μ*a μ^2/2-2*b μ))
  unfold loss
  rw [integral_add,integral_add,integral_add,
    integral_add h.third (h.int_up_sq.const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul,h.mean,
    integral_const,probReal_univ,one_smul]
  change ρ μ + (B μ*b μ^2/2-2*a μ)*q μ + (B μ*a μ^2/2-2*b μ)*p μ +
    (a μ^2-B μ*b μ)*0 + B μ/2 = ρ μ-B μ
  linear_combination B μ/2 * (h.qb_sq + h.pa_sq + h.p_add_q) - 2*h.aq_bp
  all_goals first | exact hi | exact hj | exact hj.add (h.int_id.const_mul _) | exact h.int_id.const_mul _ | exact h.int_down_sq.const_mul _ | exact integrable_const _

lemma ab_one : a μ*b μ = 1 := by
  unfold a b
  rw [div_mul_div_comm,← sq,h.r_sq,mul_comm (q μ),div_self (mul_pos h.p_pos h.q_pos).ne']

lemma slope : a μ^2+b μ^2 = B μ*(a μ+b μ) := by
  linear_combination a μ^2 * h.p_add_q * (-1) - b μ^2 * h.p_add_q +
    (a μ+b μ)*h.aq_bp - (p μ+q μ)*h.ab_one + h.pa_sq + h.qb_sq

lemma B_ge_one : 1 ≤ B μ := by
  have hr : r μ ≤ 1/2 := by nlinarith [h.r_sq,sq_nonneg (p μ-1/2),h.p_add_q,congrArg (fun x : ℝ => p μ*x) h.p_add_q]
  rw [B,le_div_iff₀ h.r_pos]
  nlinarith [h.r_sq,h.r_pos]

end Standard
end Zolotarev.Match
