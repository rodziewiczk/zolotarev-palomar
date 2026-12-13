module

public import Proof.CentralKernel

@[expose] public section

/-! Cancellation of the pole before taking absolute values. -/
noncomputable section
namespace Zolotarev.Central
open MeasureTheory Set Real BerryEsseen Match Phase Frequency Bridge Seven.Comparison

def turn (y : ℝ) : ℂ := Complex.exp (((-y:ℝ):ℂ)*Complex.I)
lemma turn_norm (y : ℝ) : ‖turn y‖ = 1 := Complex.norm_exp_ofReal_mul_I _
lemma turn_re (y : ℝ) : (turn y).re = cos y := by
  simp [turn,Complex.exp_re]
lemma turn_im (y : ℝ) : (turn y).im = -sin y := by
  simp [turn,Complex.exp_im]

lemma pole_identity (s y g k : ℝ) (A : ℂ) :
    (prawitzKernelK2 s * turn y * A).re =
      cos y*g + (sin y*g+cos y*k)/(π*s) +
      (Complex.I * turn y * (A - (g:ℂ) + Complex.I*(k:ℂ))).re/(π*s) +
      (turn y * (A-(g:ℂ))).re + (regular s * turn y * A).re := by
  rw [show prawitzKernelK2 s = Complex.I / ((π*s:ℝ):ℂ) + 1 + regular s by unfold regular;ring]
  rw [div_eq_mul_inv,← Complex.ofReal_inv]
  simp only [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,
    Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,Complex.ofReal_im,turn_re,turn_im]
  ring

lemma pole_bound {s : ℝ} (hs : s ∈ half) (y g k : ℝ) (A : ℂ) :
    (prawitzKernelK2 s * turn y * A).re - sin y*g/(π*s) ≤
      cos y*g + (cos y*k + ‖A-(g:ℂ)+Complex.I*(k:ℂ)‖)/(π*s) +
      ‖A-(g:ℂ)‖ + 3*s*‖A‖ := by
  have hp := hs.1
  have h₁ := Complex.re_le_norm (Complex.I * turn y * (A-(g:ℂ)+Complex.I*(k:ℂ)))
  have h₂ := Complex.re_le_norm (turn y * (A-(g:ℂ)))
  have h₃ := Complex.re_le_norm (regular s * turn y * A)
  rw [norm_mul,norm_mul,Complex.norm_I,turn_norm,one_mul,one_mul] at h₁
  rw [norm_mul,turn_norm,one_mul] at h₂
  rw [norm_mul,norm_mul,turn_norm,mul_one] at h₃
  rw [pole_identity s y g k]
  simp only [add_div]
  linarith only [div_le_div_of_nonneg_right h₁ (by positivity : 0 ≤ π*s),h₂,
    h₃.trans (mul_le_mul_of_nonneg_right (norm_regular hs) (norm_nonneg A))]

end Zolotarev.Central
