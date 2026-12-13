module

public import Proof.CentralSecond

@[expose] public section

noncomputable section
namespace Zolotarev.Central
open MeasureTheory Set Real BerryEsseen Match Phase Frequency Bridge Seven.Comparison Seven.Smoothing

def regular (s : ℝ) := prawitzKernelK2 s - Complex.I / ((π*s:ℝ):ℂ) - 1

variable {s : ℝ}

lemma cubic_small (hs : s ∈ half) : 0 ≤ cubic s ∧ cubic s ≤ 2*s := by
  have hp := hs.1
  have hq := hs.2
  unfold cubic
  constructor
  · positivity
  · nlinarith [mul_le_mul_of_nonneg_right (show s^2 ≤ 1/4 by nlinarith) hp.le]

lemma norm_regular (hs : s ∈ half) : ‖regular s‖ ≤ 3*s := by
  have hp := hs.1
  have hq := hs.2
  have hr : (regular s).re = -s := by
    rw [regular,Complex.sub_re,Complex.sub_re,prawitzKernelK2_re,
      div_eq_mul_inv,← Complex.ofReal_inv]
    simp
  have hi : (regular s).im = -(1-s)*(1/(π*s)-cos (π*s)/sin (π*s)) := by
    rw [regular,Complex.sub_im,Complex.sub_im,prawitzKernelK2_im,
      div_eq_mul_inv,← Complex.ofReal_inv,Complex.mul_im]
    simp only [Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
      Complex.one_im,prawitzCotReal]
    have he : s*(π*s)⁻¹ = 1/π := by field_simp
    rw [one_div (π*s)]
    linarith
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  obtain ⟨hl,hu⟩ := cot_high (show s ∈ Ioc (0:ℝ) (5/8) from ⟨hp,by linarith⟩)
  rw [hr,hi,abs_mul,abs_neg,abs_neg,abs_of_pos hp,abs_of_nonneg hl,
    abs_of_pos (by linarith : 0 < 1-s)]
  nlinarith [(cubic_small hs).2]

lemma norm_reflected (hs : s ∈ half) : ‖prawitzKernelK2 (1-s)‖ ≤ 2*s := by
  have hp := hs.1
  have hq := hs.2
  apply (highK (show 1-s ∈ Ioo τ 1 from ⟨by unfold τ;linarith,by linarith⟩)).trans
  rw [sub_sub_cancel,kernelCap,mul_comm (2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ hp.le
  rw [sqrt_le_iff]
  obtain ⟨hl,hu⟩ := cubic_small hs
  exact ⟨by norm_num, by nlinarith⟩

end Zolotarev.Central
