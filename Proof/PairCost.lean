module

public import Proof.FixedVariance
public import Proof.Zolotarev.FixedRays

@[expose] public section

/-! A common interface for the two short samples. The prediction
costs are pointwise. Only this file integrates the two alternatives. -/

noncomputable section
namespace Zolotarev.Short

open MeasureTheory Set Real Match SplitAt Cut BerryEsseen

structure PairCost (μ : Measure ℝ) [IsProbabilityMeasure μ] (z C D L R : ℝ) : Prop
    extends Standard μ where
  cc : 0 ≤ C
  dd : 0 ≤ D
  ll : 0 < L
  lower : ∀ {x : ℝ}, x ≤ -z →
    0 ≤ label μ x ∧ C*label μ x ≤ p μ*loss μ x ∧ L*(x+b μ)^2 ≤ loss μ x ∧
    (x+b μ)^2 ≤ R*loss μ x ∧ (x+b μ)^2 ≤ 4*loss μ x - 4*label μ x
  upper : ∀ {x : ℝ}, -z ≤ x →
    0 ≤ 1-label μ x ∧ 1-label μ x ≤ D*loss μ x ∧
    (x-a μ)^2 ≤ R*loss μ x ∧ (x-a μ)^2 ≤ 4*loss μ x + 4*(1-label μ x)

namespace PairCost

variable {z C D L R : ℝ}

section
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] (h : PairCost μ z C D L R)
include h

theorem mass_cost :
    C*(p μ-μ.real (ray z)) ≤ p μ*excess μ ∧
    μ.real (ray z)-p μ ≤ D*excess μ := by
  let f := (ray z).indicator (fun _ => (1:ℝ))
  have hi : Integrable f μ := (integrable_const _).indicator (measurable_ray z)
  have hj := h.toStandard.int_loss
  have hk := h.toStandard.int_label
  have hm : (∫ x, f x ∂μ) = μ.real (ray z) := by
    simpa [f] using (integral_indicator_const (μ := μ) (1:ℝ) (measurable_ray z))
  have hc := (hi.sub hk)
  have hu := integral_mono hc (hj.const_mul D) (by
    intro x
    change f x - label μ x ≤ D*loss μ x
    by_cases hx : x ∈ (ray z)
    · rw [show f x = 1 from indicator_of_mem hx _]
      exact (h.upper (le_of_lt (show -(z:ℝ) < x from hx))).2.1
    · rw [show f x = 0 from indicator_of_notMem hx _]
      linarith [(h.lower (le_of_not_gt hx)).1,mul_nonneg h.dd (h.toStandard.loss_nonneg x)])
  have hl := integral_mono ((hk.sub hi).const_mul C) (hj.const_mul (p μ)) (by
    intro x
    change C*(label μ x-f x) ≤ p μ*loss μ x
    by_cases hx : x ∈ (ray z)
    · rw [show f x = 1 from indicator_of_mem hx _]
      linarith [mul_nonneg h.cc (h.upper (le_of_lt (show -(z:ℝ) < x from hx))).1,
        mul_nonneg h.toStandard.p_pos.le (h.toStandard.loss_nonneg x)]
    · rw [show f x = 0 from indicator_of_notMem hx _,sub_zero]
      exact (h.lower (le_of_not_gt hx)).2.1)
  simp only [Pi.sub_apply,integral_const_mul,integral_sub hi hk,integral_sub hk hi,
    hm,h.toStandard.label_eq,h.toStandard.loss_eq] at hu hl
  exact ⟨hl,hu⟩

end

variable {P : ProbabilityMeasure ℝ} (h : PairCost P z C D L R) (v : Valid z P)
include h v

theorem low_bound :
    L*(1-prob z P)*(gap z P^2 * second (left z P)) ≤ excess P := by
  have he := v.prediction v.left_ne (measurable_ray _).compl (-b P) L h.ll
    (fun x hx => by rw [sub_neg_eq_add]; exact (h.lower (le_of_not_gt hx)).2.2.1)
  unfold left
  linarith only [v.cost_sum,mul_le_mul_of_nonneg_left he v.neg.le,
    mul_nonneg v.pos.le (v.cost_nonneg (ray z))]

theorem total_bound :
    variance (left z P) (right z P) (prob z P) ≤ R*excess P*width z P := by
  have he := v.pooled (h.toStandard.int_loss.const_mul R)
    (fun x hx => by
      change _ ≤ R*loss P x
      exact (h.lower hx).2.2.2.1)
    (fun x hx => (h.upper hx.le).2.2.1)
  simpa only [integral_const_mul,h.toStandard.loss_eq] using he

theorem tilted_bound :
    variance (left z P) (right z P) (prob z P) ≤
      (4*excess P + 4*(prob z P-p P))*width z P := by
  let f := (ray z).indicator (fun _ => (1:ℝ))
  have hi : Integrable f P := (integrable_const _).indicator (measurable_ray _)
  have hj := h.toStandard.int_loss
  have hk := h.toStandard.int_label
  have hm : (∫ x, f x ∂(P:Measure ℝ)) = prob z P := by
    simpa [f,prob,Measure.real,ProbabilityMeasure.coeFn_def,ENNReal.coe_toNNReal_eq_toReal] using
      (integral_indicator_const (μ := (P:Measure ℝ)) (1:ℝ) (measurable_ray z))
  have hb : ∀ x ≤ -(z:ℝ), (x+b P)^2 ≤ 4*loss P x + 4*(f x-label P x) := by
    intro x hx
    rw [show f x = 0 from indicator_of_notMem (show x ∉ ray z from not_lt.mpr hx) _]
    linarith only [(h.lower hx).2.2.2.2]
  have hu : ∀ x > -(z:ℝ), (x-a P)^2 ≤ 4*loss P x + 4*(f x-label P x) := by
    intro x hx
    rw [show f x = 1 from indicator_of_mem (show x ∈ ray z from hx) _]
    exact (h.upper hx.le).2.2.2
  have he := v.pooled ((hj.const_mul 4).add ((hi.sub hk).const_mul 4)) hb hu
  have hi' : Integrable (fun x => f x-label P x) P := hi.sub hk
  change _ ≤ (∫ x, 4*loss P x + 4*(f x-label P x) ∂(P:Measure ℝ))*width z P at he
  rw [integral_add (hj.const_mul 4) (hi'.const_mul 4),integral_const_mul,
    integral_const_mul,integral_sub hi hk,h.toStandard.label_eq,h.toStandard.loss_eq,hm] at he
  exact he

end PairCost
end Zolotarev.Short
