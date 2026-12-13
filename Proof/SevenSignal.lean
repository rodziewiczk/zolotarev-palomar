module

public import Proof.SevenNormalChords

@[expose] public section

/-!
The low-frequency integrand with the uncentered Bernoulli generating
function. The pole only costs a factor of the integration variable
after two differentiations.
-/

noncomputable section
namespace Zolotarev.Seven.Direct

open MeasureTheory Set Real BerryEsseen Comparison Phase Match Filter Bridge
open scoped Topology
variable {s x y r t : ℝ}

open Tariff

def angle (s : ℝ) : ℂ := ↑(2*π*s)*Complex.I
def shift (s : ℝ) := Complex.exp (angle s)-1
def gen (s : ℝ) (p : ℂ) := 1+p*shift s
def phaseAt (s : ℝ) (t : ℂ) := Complex.exp (-angle s*t)
def signal (m : Model) (p t s : ℝ) := (prawitzKernelK2 s*phaseAt s t*gen s p^m.n).re

lemma phase_norm (s t : ℝ) : ‖phaseAt s t‖ = 1 := by
  rw [phaseAt,show -angle s*(t:ℂ)=↑(-(2*π*s*t))*Complex.I by unfold angle; push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma gen_eq (s : ℝ) (p : ℂ) : gen s p = p*Complex.exp (angle s)+(1-p) := by
  unfold gen shift
  ring

lemma gen_norm {p : ℝ} (hp : p ∈ band) (s : ℝ) : ‖gen s p‖ ≤ 1 := by
  have hp₁ : 0 ≤ p := by linarith [hp.1]
  have hp₂ : 0 ≤ 1-p := by linarith [hp.2]
  rw [gen_eq]
  apply (norm_add_le _ _).trans
  rw [norm_mul,angle,Complex.norm_exp_ofReal_mul_I,← Complex.ofReal_one,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp₁,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp₂]
  linarith

lemma shift_le (s : ℝ) : ‖shift s‖ ≤ ‖angle s‖ := by
  have he := norm_expImagTaylorRem_le 1 (2*π*s)
  rw [shift,angle,mul_comm _ Complex.I,norm_mul,Complex.norm_I,Complex.norm_real,
    Real.norm_eq_abs]
  simpa [expImagTaylorRem] using he

lemma weighted_bound (hs : s ∈ half) : s*‖prawitzKernelK2 s‖ ≤ 0.5 := by
  have he : 0 ≤ s*(1-s) := mul_nonneg hs.1.le (by linarith [hs.2])
  have hu : s*(1-s) ≤ 1/4 := by nlinarith [sq_nonneg (s-1/2)]
  have ht := (gap_signs hs).2
  have hh : 1/π - s*(1-s)*cotGap s ≤ 1/3 := by
    linarith [mul_nonneg he (gap_bound hs).1,
      show 1/π ≤ (1:ℝ)/3 by rw [div_le_iff₀ pi_pos]; linarith [pi_gt_d2]]
  rw [norm_weighted hs,sqrt_le_iff]
  exact ⟨by norm_num,by linarith [pow_le_pow_left₀ he hu 2,pow_le_pow_left₀ (sub_nonneg.mpr ht) hh 2]⟩

lemma kernel_angle (hs : s ∈ half) : ‖prawitzKernelK2 s‖*‖angle s‖^2 ≤ 20*s := by
  rw [angle,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one,sq_abs]
  have hh : (2*π)^2 ≤ 40 := by nlinarith [pi_pos,pi_lt_d2]
  have ht := mul_le_mul (weighted_bound hs) hh (sq_nonneg _) (by norm_num)
  linarith only [mul_le_mul_of_nonneg_right ht hs.1.le]

end Zolotarev.Seven.Direct
