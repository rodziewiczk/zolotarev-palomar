module

public import Proof.SixPredict
public import Proof.FixedVariance

@[expose] public section

noncomputable section
namespace Zolotarev.Six

open MeasureTheory Set Real Match SplitAt Cut BerryEsseen

namespace Zone

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] (h : Zone μ)
include h

theorem mass_cost :
    0.68*(p μ-μ.real (ray 0.30)) ≤ p μ*excess μ ∧
    μ.real (ray 0.30)-p μ ≤ 3.34*excess μ := by
  let f := (ray 0.30).indicator (fun _ => (1:ℝ))
  have hi : Integrable f μ := (integrable_const _).indicator (measurable_ray 0.30)
  have hj := h.toStandard.int_loss
  have hk := h.toStandard.int_label
  have hm : (∫ x, f x ∂μ) = μ.real (ray 0.30) := by
    simpa [f] using (integral_indicator_const (μ := μ) (1:ℝ) (measurable_ray 0.30))
  have hc := (hi.sub hk)
  have hu := integral_mono hc (hj.const_mul 3.34) (by
    intro x
    change f x - label μ x ≤ 3.34*loss μ x
    by_cases hx : x ∈ (ray 0.30)
    · rw [show f x = 1 from indicator_of_mem hx _]
      exact (h.upper (le_of_lt (show -(0.30:ℝ) < x from hx))).2.1
    · rw [show f x = 0 from indicator_of_notMem hx _]
      linarith [(h.lower (le_of_not_gt hx)).1,h.toStandard.loss_nonneg x])
  have hl := integral_mono ((hk.sub hi).const_mul 0.68) (hj.const_mul (p μ)) (by
    intro x
    change 0.68*(label μ x-f x) ≤ p μ*loss μ x
    by_cases hx : x ∈ (ray 0.30)
    · rw [show f x = 1 from indicator_of_mem hx _]
      linarith [(h.upper (le_of_lt (show -(0.30:ℝ) < x from hx))).1,
        mul_nonneg h.toStandard.p_pos.le (h.toStandard.loss_nonneg x)]
    · rw [show f x = 0 from indicator_of_notMem hx _,sub_zero]
      exact (h.lower (le_of_not_gt hx)).2.1)
  simp only [Pi.sub_apply,integral_const_mul,integral_sub hi hk,integral_sub hk hi,
    hm,h.toStandard.label_eq,h.toStandard.loss_eq] at hu hl
  exact ⟨hl,hu⟩

end Zone

variable {P : ProbabilityMeasure ℝ} (h : Zone P) (v : Valid 0.30 P)
include h v

theorem low_bound :
    0.90*(1-prob 0.30 P)*(gap 0.30 P^2 * second (left 0.30 P)) ≤ excess P := by
  have he := v.prediction v.left_ne (measurable_ray _).compl (-b P) 0.90 (by norm_num)
    (fun x hx => by rw [sub_neg_eq_add]; exact (h.lower (le_of_not_gt hx)).2.2)
  unfold left
  linarith only [v.cost_sum,mul_le_mul_of_nonneg_left he v.neg.le,
    mul_nonneg v.pos.le (v.cost_nonneg (ray 0.30))]

theorem total_bound :
    variance (left 0.30 P) (right 0.30 P) (prob 0.30 P) ≤ 9.8*excess P*width 0.30 P := by
  have he := v.pooled (h.toStandard.int_loss.const_mul 9.8)
    (fun x hx => by
      change _ ≤ 9.8*loss P x
      linarith only [(h.lower hx).2.2,h.toStandard.loss_nonneg x])
    (fun x hx => (h.upper hx.le).2.2.1)
  simpa only [integral_const_mul,h.toStandard.loss_eq] using he

theorem tilted_bound :
    variance (left 0.30 P) (right 0.30 P) (prob 0.30 P) ≤
      (4*excess P + 2.8*(prob 0.30 P-p P))*width 0.30 P := by
  let f := (ray 0.30).indicator (fun _ => (1:ℝ))
  have hi : Integrable f P := (integrable_const _).indicator (measurable_ray _)
  have hj := h.toStandard.int_loss
  have hk := h.toStandard.int_label
  have hm : (∫ x, f x ∂(P:Measure ℝ)) = prob 0.30 P := by
    simpa [f,prob,Measure.real,ProbabilityMeasure.coeFn_def,ENNReal.coe_toNNReal_eq_toReal] using
      (integral_indicator_const (μ := (P:Measure ℝ)) (1:ℝ) (measurable_ray 0.30))
  have hb : ∀ x ≤ -(0.30:ℝ), (x+b P)^2 ≤ 4*loss P x + 2.8*(f x-label P x) := by
    intro x hx
    rw [show f x = 0 from indicator_of_notMem (show x ∉ ray 0.30 from not_lt.mpr hx) _]
    obtain ⟨_,ha,hb⟩ := h.lower hx
    linarith only [ha,hb,mul_le_mul_of_nonneg_right h.range.2 (h.toStandard.loss_nonneg x),
      h.toStandard.loss_nonneg x]
  have hu : ∀ x > -(0.30:ℝ), (x-a P)^2 ≤ 4*loss P x + 2.8*(f x-label P x) := by
    intro x hx
    rw [show f x = 1 from indicator_of_mem (show x ∈ ray 0.30 from hx) _]
    exact (h.upper hx.le).2.2.2
  have he := v.pooled ((hj.const_mul 4).add ((hi.sub hk).const_mul 2.8)) hb hu
  have hi' : Integrable (fun x => f x-label P x) P := hi.sub hk
  change _ ≤ (∫ x, 4*loss P x + 2.8*(f x-label P x) ∂(P:Measure ℝ))*width 0.30 P at he
  rw [integral_add (hj.const_mul 4) (hi'.const_mul 2.8),integral_const_mul,
    integral_const_mul,integral_sub hi hk,h.toStandard.label_eq,h.toStandard.loss_eq,hm] at he
  exact he

end Zolotarev.Six
