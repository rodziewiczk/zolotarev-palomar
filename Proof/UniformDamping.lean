module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Proof.UniformKernel

@[expose] public section

noncomputable section
namespace Zolotarev.Uniform
open MeasureTheory Set Real BerryEsseen Match Phase Frequency Seven.Comparison Seven.Tariff
open Central (gauss)

variable {d n k : ℕ} {D a s t u : ℝ}

lemma damp_aux {r c : ℝ} (a : ℝ) (hr : 0 ≤ r) (ht : c*s^2 ≤ t) :
    damping a r t ≤ exp (-(r*c*(a*s)^2/2)) := by
  rw [damping,exp_le_exp]
  have hh : c*s^2 ≤ boost t := by unfold boost;linarith [sq_nonneg t]
  linarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg hr (sq_nonneg a))]

lemma damp_low {r c w : ℝ} (a : ℝ) (hr : 0 ≤ r) (ht : c*s^2 ≤ t) (hw : w^2 ≤ r*c) :
    damping a r t ≤ gauss (w*(a*s)) := by
  apply (damp_aux a hr ht).trans
  rw [gauss,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hw (sq_nonneg (a*s))]

lemma damp_high {r c w : ℝ} (ha : 1.6 ≤ a*s) (hr : 0 ≤ r) (ht : c*s^2 ≤ t)
    (hw : 7.1+w ≤ r*c) : 7500*damping a r t ≤ exp (-(w*(a*s)^2/2)) := by
  have he : 7500 ≤ exp 9 := by
    have hh : 2.7 ≤ exp 1 := by linarith [Real.exp_one_gt_d9]
    have hi := pow_le_pow_left₀ (by norm_num) hh 9
    rw [← exp_nat_mul] at hi
    norm_num at hi
    linarith
  apply (mul_le_mul he (damp_aux a hr ht) (exp_pos _).le (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  linarith only [pow_le_pow_left₀ (by norm_num) ha 2,
    mul_le_mul_of_nonneg_right hw (sq_nonneg (a*s))]

lemma damp_A (ha : 16 ≤ a) (hs : s ∈ half) (hh : s ≤ 0.1) :
    60*s*damping a (17/19) (aProfile s) ≤ 1.875*gauss (5*(a*s)) := by
  have hp := hs.1
  have ht := damp_low a (by norm_num : (0:ℝ) ≤ 17/19) (local_prof hs hh).2.2
    (by norm_num : (5.8:ℝ)^2 ≤ 17/19*38)
  apply (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 60*s)).trans
  have he : 32*s ≤ exp (4*(a*s)^2) := by
    linarith only [mul_le_mul_of_nonneg_right ha hp.le,sq_nonneg (2*(a*s)-1),
      add_one_le_exp (4*(a*s)^2),hp]
  have hi := mul_le_mul_of_nonneg_right he (show 0 ≤ gauss (5.8*(a*s)) from (exp_pos _).le)
  have hu : exp (4*(a*s)^2)*gauss (5.8*(a*s)) ≤ gauss (5*(a*s)) := by
    rw [gauss,gauss,← exp_add,exp_le_exp]
    linarith only [sq_nonneg (a*s)]
  linarith only [hi,hu]

lemma damp_B (ha : 1.6 ≤ a*s) (hs : s ∈ half) :
    60*s*(a*s)^2*damping a (17/19) (aProfile s) ≤ 0.004*gauss (a*s) := by
  have ht := damp_high ha (by norm_num : (0:ℝ) ≤ 17/19) (global_prof hs).2.2.1
    (by norm_num : (7.1:ℝ)+3 ≤ 17/19*12)
  have he : (a*s)^2 ≤ exp ((a*s)^2) := by linarith [add_one_le_exp ((a*s)^2)]
  have hi := mul_le_mul he ht (by unfold damping; positivity) (exp_pos _).le
  rw [← exp_add,show (a*s)^2+ -(3*(a*s)^2/2) = -(a*s)^2/2 by ring] at hi
  unfold gauss
  linarith only [hi,mul_le_mul_of_nonneg_right hs.2.le
    (show 0 ≤ (a*s)^2*damping a (17/19) (aProfile s) by unfold damping; positivity)]

lemma end_small (ha : 16 ≤ a) : boundary a ≤ 0.001 := by
  have hp : 0 < a := by linarith
  have he : a^2 ≤ exp (a^2) := by linarith [add_one_le_exp (a^2)]
  have hu := damp_low a (by norm_num : (0:ℝ) ≤ 1) (s := 1) (t := 4) (c := 4)
    (by norm_num) (by norm_num : (2:ℝ)^2 ≤ 1*4)
  unfold boundary
  apply (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ a*0.2965)).trans
  rw [gauss,show -(2*(a*1))^2/2 = -(a^2+a^2) by ring,exp_neg,exp_add,
    ← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  have hh : 256 ≤ a^2 := by nlinarith
  linarith only [mul_le_mul he he (sq_nonneg _) (exp_pos _).le,
    mul_le_mul_of_nonneg_right hh (sq_nonneg a),mul_le_mul_of_nonneg_left ha hp.le,hp]

end Zolotarev.Uniform
