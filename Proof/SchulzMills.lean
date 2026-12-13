module

public import Proof.SchulzNormal

@[expose] public section

/-! A Mills inequality with a fixed comparison slope. -/
noncomputable section
namespace Zolotarev.Schulz
open Real Set BerryEsseen Bridge
open Filter MeasureTheory ProbabilityTheory
open scoped Topology

lemma mills {t : ℝ} : t*tail t ≤ density t := by
  let f := fun y => density y-t*tail y
  have hd (x : ℝ) : HasDerivAt f (-x*density x-t*(-density x)) x :=
    (density_deriv x).sub ((tail_deriv x).const_mul t)
  have he : AntitoneOn f (Ici t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have hh : t ≤ x := interior_subset hx
    rw [(hd x).deriv]
    linarith only [mul_le_mul_of_nonneg_right hh (density_pos x).le]
  have hl : Tendsto f atTop (𝓝 0) := by
    unfold f
    simpa only [mul_zero,sub_zero] using density_lim.sub (tail_lim.const_mul t)
  apply sub_nonneg.mp
  apply le_of_tendsto hl
  filter_upwards [eventually_ge_atTop t] with x hx
  exact he (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx

lemma outer_tail {t : ℝ} (ht : 0 ≤ t) : t*tail t ≤ 1/3 := by
  rcases le_total t (2/3) with h|h
  · have hh : tail t ≤ tail 0 := cdf_mono (neg_le_neg ht)
    rw [tail_zero] at hh
    linarith only [mul_le_mul_of_nonneg_left hh ht,h]
  apply mills.trans
  rw [density,exp_neg,div_le_iff₀ normalScale_pos,inv_le_iff_one_le_mul₀ (exp_pos _)]
  have he : 11/9 ≤ exp (t^2/2) := by
    linarith only [add_one_le_exp (t^2/2),pow_le_pow_left₀ (by norm_num) h 2]
  linarith only [mul_le_mul normalScale_window.1 he (by norm_num) normalScale_pos.le]

lemma normal_curve (t : ℝ) : t*density t ≤ 1/4 := by
  rcases le_total t 0 with ht|ht
  · linarith only [mul_nonpos_of_nonpos_of_nonneg ht (density_pos t).le]
  have he : t*exp (1/2) ≤ exp (t^2/2) := by
    have hh := add_one_le_exp (t^2/2-1/2)
    rw [exp_sub,le_div_iff₀ (exp_pos _)] at hh
    linarith only [hh,mul_nonneg (sq_nonneg (t-1)) (exp_pos (1/2)).le]
  have hf : 13/8 ≤ exp (1/2) := by linarith only [exp2 (by norm_num : (0:ℝ) ≤ 1/2)]
  have hg := mul_le_mul_of_nonneg_left hf ht
  rw [density,exp_neg,← mul_div_assoc,div_le_iff₀ normalScale_pos,
    ← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  linarith only [he,hg,ht,mul_le_mul_of_nonneg_right normalScale_window.1 (exp_pos (t^2/2)).le]

end Zolotarev.Schulz
