module

public import Proof.UniformProfile

@[expose] public section

noncomputable section
namespace Zolotarev.Uniform
open MeasureTheory Set Real BerryEsseen Match Phase Frequency Seven.Comparison Seven.Tariff

variable {d n k : ℕ} {D a s t u : ℝ}

lemma pole (hs : s ∈ half) :
    s*‖prawitzKernelK2 s‖ ≤ 1 ∧ (s ≤ 0.1 → s*‖prawitzKernelK2 s‖ ≤ 0.335) := by
  rw [norm_weighted hs]
  have h : 0 ≤ s*(1-s) := by nlinarith [hs.1,hs.2]
  have h' : s*(1-s) ≤ s := by nlinarith [sq_nonneg s]
  have hx : 1/π ≤ 0.319 := by rw [div_le_iff₀ pi_pos];linarith [pi_gt_d4]
  have hy : 1/π-s*(1-s)*cotGap s ≤ 0.319 := by
    linarith [mul_nonneg h (gap_bound hs).1]
  have hh := pow_le_pow_left₀ (sub_nonneg.mpr (gap_signs hs).2) hy 2
  constructor
  · rw [sqrt_le_iff]
    exact ⟨by norm_num,by linarith only [hh,pow_le_pow_left₀ h (h'.trans hs.2.le) 2]⟩
  intro ht
  rw [sqrt_le_iff]
  exact ⟨by norm_num,by linarith only [hh,pow_le_pow_left₀ h (h'.trans ht) 2]⟩

lemma kernel_flip (hs : s ∈ half) : ‖prawitzKernelK2 (1-s)‖ ≤ 1.5*s := by
  rw [norm_prawitzKernelK2_eq_of_ne_one (by linarith [hs.1] : 1-s ≠ 1),
    sub_sub_cancel,abs_of_pos hs.1,mul_comm (1.5:ℝ)]
  apply mul_le_mul_of_nonneg_left _ hs.1.le
  rw [sqrt_le_iff]
  have hi := pow_le_pow_left₀ (gap_bound hs).1 (gap_bound hs).2 2
  unfold cotGap at hi
  exact ⟨by norm_num,by linarith only [hi]⟩

lemma slope_small (hs : s ∈ half) (hh : s ≤ 0.1) : ‖slopeK s‖ ≤ 1 := by
  have hp := hs.1
  have ht := Seven.Smoothing.cot_high (show s ∈ Ioc (0:ℝ) (5/8) from ⟨hp,by linarith⟩)
  have he : cotGap s ≤ 0.2 := by
    apply ht.2.trans
    unfold Seven.Smoothing.cubic
    linarith only [hh,pow_le_pow_left₀ hp.le hh 3]
  have hx : 0 ≤ π*s*(1-s) := mul_nonneg (by positivity) (by linarith)
  have hz : π*s*(1-s) ≤ 3.15*s := by
    nlinarith only [mul_nonneg pi_pos.le (sq_nonneg s),mul_le_mul_of_nonneg_right
      (show π ≤ 3.15 by linarith [pi_lt_d4]) hp.le]
  have hv : π*s*(1-s)*(1+cotGap s^2) - cotGap s ≤ 3.3*s := by
    linarith only [hz,(gap_bound hs).1,pow_le_pow_left₀ (gap_bound hs).1 he 2,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (gap_bound hs).1 he 2) hx,hp]
  have hi := pow_le_pow_left₀ (sub_nonneg.mpr (gap_signs hs).1) hv 2
  rw [Complex.norm_eq_sqrt_sq_add_sq,sqrt_le_iff]
  simp only [slopeK,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,slopeIm]
  exact ⟨by norm_num,by nlinarith only [hi,mul_le_mul_of_nonneg_right hh hp.le,hp]⟩

end Zolotarev.Uniform
