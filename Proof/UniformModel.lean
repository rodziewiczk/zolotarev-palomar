module

public import Proof.UniformDamping

@[expose] public section

noncomputable section
namespace Zolotarev.Uniform
open MeasureTheory Set Real BerryEsseen Match Phase Frequency Seven.Comparison Seven.Tariff
open Central (gauss)

variable {d n k : ℕ} {D a s t u : ℝ}

def modelV (u : ℝ) := 14*u^2*gauss (5.6*u) + 0.01*u^2*gauss (2*u)
def modelG (u : ℝ) := 1.875*u^2*gauss (5*u) + gauss (6.1*u) + 0.005*gauss u

lemma freq_aux (ha : 16 ≤ a) (hs : s ∈ half) :
    (2*π)^3/12 * (s*‖prawitzKernelK2 s‖) *
    (damping a (18/19) (ray s) + damping a (18/19) (cosine s)) ≤
      14*gauss (5.6*(a*s)) + 0.01*gauss (2*(a*s)) := by
  have hh : (2*π)^3/12 ≤ 20.7 := by
    linarith only [pow_le_pow_left₀ (by positivity : 0 ≤ 2*π)
      (by linarith [pi_lt_d4] : 2*π ≤ 6.284) 3]
  have hp := hs.1
  have he := mul_le_mul_of_nonneg_right hh (show 0 ≤ s*‖prawitzKernelK2 s‖ by positivity)
  have he' : 0 ≤ damping a (18/19) (ray s) + damping a (18/19) (cosine s) := by
    unfold damping; positivity
  rcases le_or_gt s 0.1 with h|h
  · have hb := local_prof hs h
    have hc : (2*π)^3/12 * (s*‖prawitzKernelK2 s‖) ≤ 7 := by
      linarith only [he,(pole hs).2 h]
    apply le_add_of_le_of_nonneg _ (by unfold gauss; positivity)
    have h₁ := damp_low a (by norm_num : (0:ℝ) ≤ 18/19) hb.2.1
      (by norm_num : (5.6:ℝ)^2 ≤ 18/19*34)
    have h₂ := damp_low a (by norm_num : (0:ℝ) ≤ 18/19) hb.1
      (by norm_num : (5.6:ℝ)^2 ≤ 18/19*38)
    linarith only [mul_le_mul_of_nonneg_right hc he',h₁,h₂]
  · have hb := global_prof hs
    have hc : (2*π)^3/12 * (s*‖prawitzKernelK2 s‖) ≤ 21 := by linarith only [he,(pole hs).1]
    have ht : 1.6 ≤ a*s := by nlinarith
    apply le_add_of_nonneg_of_le (by unfold gauss; positivity)
    have h₁ := damp_high ht (by norm_num : (0:ℝ) ≤ 18/19) hb.2.1
      (by norm_num : (7.1:ℝ)+4 ≤ 18/19*14)
    have h₂ := damp_high ht (by norm_num : (0:ℝ) ≤ 18/19) hb.1
      (by norm_num : (7.1:ℝ)+4 ≤ 18/19*16)
    rw [gauss,show -(2*(a*s))^2/2 = -(4*(a*s)^2/2) by ring]
    linarith only [mul_le_mul_of_nonneg_right hc he',he',h₁,h₂]

lemma freq_model (ha : 16 ≤ a) (hs : s ∈ half) : freq a s ≤ a*modelV (a*s) := by
  have hp : 0 < a := by linarith
  unfold freq modelV
  linarith only [mul_le_mul_of_nonneg_right (freq_aux ha hs) (by positivity : 0 ≤ a*(a*s)^2)]

lemma move_model (ha : 16 ≤ a) (hs : s ∈ half) : move a s ≤ a*modelG (a*s) := by
  have hp : 0 < a := by linarith
  have hx := hs.1
  have hb := global_prof hs
  have he := mul_le_mul (kernel_flip hs) hb.2.2.2 (a_nonneg hs) (by positivity)
  have ht := mul_le_mul_of_nonneg_left he
    (show 0 ≤ a^3*damping a (17/19) (aProfile s) by unfold damping;positivity)
  have hu := mul_le_mul_of_nonneg_left (slope_bound hs)
    (show 0 ≤ a*damping a 1 (cosine s) by unfold damping; positivity)
  unfold move modelG
  rcases le_or_gt s 0.1 with h|h
  · have hi := damp_low a (by norm_num : (0:ℝ) ≤ 1) (local_prof hs h).1
      (by norm_num : (6.1:ℝ)^2 ≤ 1*38)
    have hj := mul_le_mul (slope_small hs h) hi (exp_pos _).le (by norm_num)
    linarith only [ht,mul_le_mul_of_nonneg_left hj hp.le,
      mul_le_mul_of_nonneg_left (damp_A ha hs h) (by positivity : 0 ≤ a*(a*s)^2),
      show 0 ≤ a*gauss (a*s) by unfold gauss; positivity]
  · have hr : 1.6 ≤ a*s := by nlinarith
    have hi := damp_high hr (by norm_num : (0:ℝ) ≤ 1) hb.1
      (by norm_num : (7.1:ℝ)+1 ≤ 1*16)
    rw [one_mul,← neg_div] at hi
    have hj : 5*damping a 1 (cosine s) ≤ 0.001*gauss (a*s) := by
      unfold gauss
      linarith only [hi,show 0 ≤ damping a 1 (cosine s) from (exp_pos _).le]
    linarith only [ht,hu,mul_le_mul_of_nonneg_left hj hp.le,mul_le_mul_of_nonneg_left
      (damp_B hr hs) hp.le,show 0 ≤ a*(a*s)^2*gauss (5*(a*s)) by unfold gauss; positivity,
      show 0 ≤ a*gauss (6.1*(a*s)) by unfold gauss; positivity]

end Zolotarev.Uniform
