module

public import Proof.FixedPartition
public import Proof.BerryBridge

@[expose] public section

/-! Variance bounds for the actual conditional laws at any negative cut. -/

noncomputable section
namespace Zolotarev.SplitAt

open MeasureTheory Set Real BerryEsseen BerryEsseen.Mixture Match Cut

def cost (P : ProbabilityMeasure ℝ) (s : Set ℝ) :=
  ∫ x, loss P x ∂(partitionComponent P s : Measure ℝ)

namespace Valid

variable {z : ℝ} {P : ProbabilityMeasure ℝ} {s : Set ℝ} (h : Valid z P)
include h

lemma std : Standard P := Bridge.standard_iff.mp h.law

lemma noise_second (hm : P s ≠ 0) :
    gap z P ^ 2 * second (noise z P s) =
      (∫ x, x^2 ∂(partitionComponent P s : Measure ℝ)) - center P s ^ 2 := by
  have he := partitionNoise_second_moment P s hm h.law.integrable_id h.law.integrable_sq
    (center P s) (gap z P) h.gap_pos.ne'
  change gap z P ^ 2 * second (noise z P s) = _ - 2*center P s*center P s + center P s^2 at he
  linarith only [he]

lemma total :
    width z P = prob z P*(1-prob z P) + variance (left z P) (right z P) (prob z P) := by
  have he := integral_marginal_partition P (ray z) (measurable_ray z) h.law.integrable_sq
  rw [compl,h.law.second_moment_one] at he
  have hl := h.noise_second h.left_ne
  have hr := h.noise_second h.right_ne
  rw [h.low_center] at hl
  rw [h.high_center] at hr
  change _ + prob z P * _ = 1 at he
  have hg := h.gap_pos
  apply mul_left_cancel₀ (pow_ne_zero 2 hg.ne')
  rw [width,inv_pow,mul_inv_cancel₀ (pow_ne_zero 2 hg.ne'),variance,left,right]
  linear_combination -he - (1-prob z P)*hl - prob z P*hr

lemma cost_sum :
    (1-prob z P)*cost P (ray z)ᶜ + prob z P*cost P (ray z) = excess P := by
  have he := integral_marginal_partition P (ray z) (measurable_ray z) h.std.int_loss
  rw [compl,h.std.loss_eq] at he
  exact he

lemma cost_nonneg (s : Set ℝ) : 0 ≤ cost P s :=
  integral_nonneg h.std.loss_nonneg

lemma predict {f : ℝ → ℝ} (hf : Integrable f P) (hm : P s ≠ 0) (hs : MeasurableSet s) (c t : ℝ)
    (ht : 0 < t) (he : ∀ x ∈ s, t*(x-c)^2 ≤ f x) :
    t*(gap z P^2 * second (noise z P s)) ≤ (∫ x, f x ∂(partitionComponent P s : Measure ℝ)) := by
  let μ : Measure ℝ := partitionComponent P s
  have hi := integrable_partitionComponent P s hm h.law.integrable_id
  have hj := integrable_partitionComponent P s hm h.law.integrable_sq
  have hk := integrable_partitionComponent P s hm hf
  have hb : Integrable (fun x => x^2-2*c*x) μ := hj.sub (hi.const_mul _)
  have hc := integral_mono_ae ((hb.add (integrable_const (c^2))).const_mul t) hk
    ((inside hs hm).mono fun x hx => by
      change t*(x^2-2*c*x+c^2) ≤ f x
      rw [show x^2-2*c*x+c^2=(x-c)^2 by ring]
      exact he x hx)
  simp only [Pi.add_apply,integral_const_mul,integral_add hb (integrable_const _),
    integral_const,probReal_univ,one_smul] at hc
  rw [h.noise_second hm]
  unfold center
  dsimp [μ] at hc
  rw [integral_sub hj (hi.const_mul _),integral_const_mul] at hc
  linarith only [hc,mul_nonneg ht.le
    (sq_nonneg ((∫ x, x ∂(partitionComponent P s : Measure ℝ))-c))]

lemma scale_variance {s c : ℝ} (he : gap z P^2*s ≤ c) : s ≤ c*width z P := by
  have hg := h.gap_pos
  rw [width,inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  exact he

lemma prediction (hm : P s ≠ 0) (hs : MeasurableSet s) (c t : ℝ)
    (ht : 0 < t) (he : ∀ x ∈ s, t*(x-c)^2 ≤ loss P x) :
    t*(gap z P^2 * second (noise z P s)) ≤ cost P s :=
  h.predict h.std.int_loss hm hs c t ht he

theorem pooled {f : ℝ → ℝ} (hf : Integrable f P)
    (hl : ∀ x ≤ -z, (x+b P)^2 ≤ f x) (hu : ∀ x > -z, (x-a P)^2 ≤ f x) :
    variance (left z P) (right z P) (prob z P) ≤ (∫ x, f x ∂P)*width z P := by
  apply h.scale_variance
  have he := integral_marginal_partition P (ray z) (measurable_ray z) hf
  rw [compl] at he
  have h₀ := h.predict hf h.left_ne (measurable_ray z).compl (-b P) 1 zero_lt_one
    (fun x hx => by rw [one_mul,sub_neg_eq_add]; exact hl x (le_of_not_gt hx))
  have h₁ := h.predict hf h.right_ne (measurable_ray z) (a P) 1 zero_lt_one
    (fun x hx => by rw [one_mul]; exact hu x hx)
  change _ + prob z P * _ = _ at he
  rw [← he,variance]
  unfold left right
  linarith only [mul_le_mul_of_nonneg_left h₀ h.neg.le,mul_le_mul_of_nonneg_left h₁ h.pos.le]

end Valid
end Zolotarev.SplitAt

namespace Zolotarev.Quarter.Input

open MeasureTheory Set Real BerryEsseen BerryEsseen.Mixture Match Cut SplitAt

variable {P : ProbabilityMeasure ℝ} (h : Input P)
include h

lemma low_prediction : 0.81*(gap (1/4) P^2 * second (left (1/4) P)) ≤ cost P (ray (1/4))ᶜ := by
  refine h.valid.prediction h.valid.left_ne measurable_upperSet.compl (-b P) 0.81 (by norm_num) ?_
  intro x hx
  rw [sub_neg_eq_add]
  exact (h.near.lower (le_of_not_gt hx)).2.2

lemma high_prediction : gap (1/4) P^2 * second (right (1/4) P) ≤ 6.04*cost P (ray (1/4)) := by
  have he := h.valid.prediction h.valid.right_ne measurable_upperSet (a P) (1/6.04) (by norm_num)
    (fun x hx => by
      linarith only [(h.near.upper (le_of_lt (show -(1/4:ℝ) < x from hx))).2.2])
  unfold right
  linarith only [he]

theorem low_bound : second (left (1/4) P) ≤ 0.040*width (1/4) P := by
  apply h.valid.scale_variance
  have hq : 0.49 ≤ 1-prob (1/4) P := by linarith [h.bounds.2]
  linarith only [h.low_prediction,h.valid.cost_sum,h.bound,
    mul_le_mul_of_nonneg_right hq (h.valid.cost_nonneg (ray (1/4))ᶜ),
    mul_nonneg h.valid.pos.le (h.valid.cost_nonneg (ray (1/4)))]

theorem overall_bound : variance (left (1/4) P) (right (1/4) P) (prob (1/4) P) ≤ 0.095*width (1/4) P := by
  apply h.valid.scale_variance
  have hl : gap (1/4) P^2*second (left (1/4) P) ≤ 6.04*cost P (ray (1/4))ᶜ := by
    linarith only [h.low_prediction,h.valid.cost_nonneg (ray (1/4))ᶜ]
  unfold variance
  linarith only [h.valid.cost_sum,h.bound,mul_le_mul_of_nonneg_left hl h.valid.neg.le,
    mul_le_mul_of_nonneg_left h.high_prediction h.valid.pos.le]

end Zolotarev.Quarter.Input
