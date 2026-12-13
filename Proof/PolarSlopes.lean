module

public import Proof.PolarSigns

@[expose] public section

/-! Convert polynomial inequalities into enclosures of the logarithmic derivatives. -/
noncomputable section
namespace Zolotarev.Projection
open Real Set
variable {v y p z : ℝ}

lemma sandwich {l r a b f x : ℝ} (ha : 0 < a) (hf : f ∈ Icc a b)
    (hx : 0 ≤ x) (hl : b*l ≤ x) (hr : x ≤ a*r) : x/f ∈ Icc l r := by
  have hp := ha.trans_le hf.1
  constructor
  · rcases le_total l 0 with h|h
    · exact h.trans (div_nonneg hx hp.le)
    rw [le_div_iff₀ hp,mul_comm]
    exact (mul_le_mul_of_nonneg_right hf.2 h).trans hl
  · have hh := nonneg_of_mul_nonneg_right (hx.trans hr) ha
    rw [div_le_iff₀ hp,mul_comm]
    exact hr.trans (mul_le_mul_of_nonneg_right hf.1 hh)

lemma factor_interval (hv : v ∈ Icc (0.13:ℝ) (1/4)) (hy : y ∈ Icc (0:ℝ) 2) :
    0 < 1-2*v*coU (y^2) ∧ factor v y ∈ Icc (1-2*v*coU (y^2)) (1-2*v*coL (y^2)) := by
  obtain ⟨hl,hu⟩ := co_bounds hy.1
  have hh : 0 ≤ 2*v := by linarith only [hv.1]
  have hc : coU (y^2) ≤ 1.5 := by
    have hc := cos_le_cos_of_nonneg_of_le_pi hy.1 (by linarith [pi_gt_three]) hy.2
    have hz : y^2 ≤ 4 := by nlinarith only [hy.1,hy.2]
    unfold coU
    linarith only [hl,hc,Phase.cos_sixth (by norm_num : (0:ℝ) ≤ 2),
      pow_le_pow_left₀ (sq_nonneg _) hz 5]
  unfold factor
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left hc hh,hv.2],
    by linarith only [mul_le_mul_of_nonneg_left hu hh],
    by linarith only [mul_le_mul_of_nonneg_left hl hh]⟩

lemma log_bounds (hv : v ∈ Icc (0.13:ℝ) (1/4)) (hy : y ∈ Icc (0:ℝ) 2) :
    sin y/factor v y ∈
      Icc (y*logSlope v (-0.000018) (y^2)) (y*logSlope v 0.000016 (y^2)) := by
  obtain ⟨ha,hf⟩ := factor_interval hv hy
  have hz : y^2 ∈ Icc (0:ℝ) 4 := ⟨sq_nonneg _,by nlinarith only [hy.1,hy.2]⟩
  apply sandwich ha hf (sin_nonneg_of_nonneg_of_le_pi hy.1 (by linarith [hy.2,pi_gt_three]))
  · rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (log_minor hv hz) hy.1).trans (si_bounds hy.1).1
  · rw [mul_left_comm]
    exact (si_bounds hy.1).2.trans (mul_le_mul_of_nonneg_left (log_major hv hz) hy.1)

lemma arg_bounds (hv : v ∈ Icc (0.13:ℝ) (1/4)) (hy : y ∈ Icc (0:ℝ) 2) :
    (1-cos y)/factor v y ∈
      Icc (y^2*argSlope v (-0.00006) (y^2)) (y^2*argSlope v 0.00035 (y^2)) := by
  obtain ⟨ha,hf⟩ := factor_interval hv hy
  have hz : y^2 ∈ Icc (0:ℝ) 4 := ⟨sq_nonneg _,by nlinarith only [hy.1,hy.2]⟩
  exact sandwich ha hf (sub_nonneg.mpr (cos_le_one y))
    ((arg_minor hv hz).trans (co_bounds hy.1).1)
    ((co_bounds hy.1).2.trans (arg_major hv hz))

end Zolotarev.Projection
