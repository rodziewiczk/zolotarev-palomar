module

public import Proof.Zolotarev.QuadraticPhase

@[expose] public section

/-!
The two price integrands and the squared distance budget for four
observations. The low estimate uses the factorization of g⁴ - f⁴.
-/

noncomputable section
namespace Zolotarev.Band

def score (k z : ℂ) := (k*z^4).re
def gap (k z : ℂ) := ‖k‖*‖z‖^4 - score k z

def lowPrice (d : ℝ) (k f : ℂ) (t : ℝ) :=
  ‖k‖*t*(4*‖f‖^3 + 6*‖f‖^2*d*t + 4*‖f‖*(d*t)^2 + (d*t)^3)

def highPrice (d : ℝ) (k f : ℂ) (l : ℝ) :=
  ‖k‖*l*(2*‖f‖^2 + d*l)

def allowance (d : ℝ) (k f : ℂ) (t l : ℝ) :=
  ‖k‖*t^2*(2*‖f‖^2 + d*l)

lemma gap_loss (k f : ℂ) : gap k f = loss k (f^2) := by
  unfold gap score loss
  rw [norm_pow,← pow_mul,← pow_mul]

variable {f g : ℂ} {δ d t l : ℝ}

lemma simple_price (k : ℂ) (ht : 0 ≤ t) (hδ : 0 ≤ δ) (hd : δ ≤ d)
    (he : ‖g-f‖ ≤ δ*t) :
    score k g - score k f ≤ δ*lowPrice d k f t := by
  have hh : ‖g‖ ≤ ‖f‖ + d*t := by
    have hu := norm_sub_norm_le g f
    linarith [mul_le_mul_of_nonneg_right hd ht]
  have h₁ : ‖g+f‖ ≤ ‖f‖ + d*t + ‖f‖ :=
    (norm_add_le _ _).trans (add_le_add_left hh _)
  have h₂ : ‖g^2+f^2‖ ≤ (‖f‖ + d*t)^2 + ‖f‖^2 := by
    apply (norm_add_le _ _).trans
    rw [norm_pow,norm_pow]
    exact add_le_add_left (pow_le_pow_left₀ (norm_nonneg _) hh _) _
  have h₃ : k*g^4 - k*f^4 = k*(g-f)*(g+f)*(g^2+f^2) := by ring
  unfold score
  rw [← Complex.sub_re,h₃]
  have hh' := hδ.trans hd
  apply (Complex.re_le_norm _).trans
  rw [norm_mul,norm_mul,norm_mul]
  have he' := mul_le_mul_of_nonneg_left he (norm_nonneg k)
  have h₄ := mul_le_mul he' h₁ (norm_nonneg _) (by positivity)
  have h₅ := mul_le_mul h₄ h₂ (norm_nonneg _) (by positivity)
  exact h₅.trans (le_of_eq (by unfold lowPrice; ring))

lemma sharp_price (k : ℂ) (hδ : 0 ≤ δ) (hd : δ ≤ d)
    (he : ‖g‖^2 ≤ ‖f‖^2 + δ*l) :
    score k g - score k f + gap k g - gap k f ≤ δ*highPrice d k f l := by
  have hh := pow_le_pow_left₀ (sq_nonneg _) he 2
  have hu := mul_le_mul_of_nonneg_left hh (norm_nonneg k)
  unfold highPrice gap
  linear_combination hu + ‖k‖*δ*l^2 * hd

lemma squared_price (k : ℂ) (hl : 0 ≤ l) (hd : δ ≤ d)
    (he : ‖g-f‖ ≤ δ*t) (hh : ‖g‖^2 ≤ ‖f‖^2 + δ*l) :
    loss k (g^2-f^2) ≤ 4*δ^2*allowance d k f t l := by
  apply (loss_le _ _).trans
  rw [sq_sub_sq,mul_comm (g+f),norm_mul,mul_pow]
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) he 2
  have h₂ : ‖g+f‖^2 ≤ 2*(2*‖f‖^2 + d*l) := by
    have h₃ := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le g f) 2
    linarith [sq_nonneg (‖g‖-‖f‖),mul_le_mul_of_nonneg_right hd hl]
  have h₄ := mul_le_mul h₁ h₂ (sq_nonneg _) (sq_nonneg _)
  apply (mul_le_mul_of_nonneg_left h₄ (show 0 ≤ 2*‖k‖ by positivity)).trans
  exact le_of_eq (by unfold allowance; ring)

end Zolotarev.Band
