module

public import Proof.SpanTaylor

@[expose] public section

noncomputable section
namespace Zolotarev.Span
open MeasureTheory Set Real BerryEsseen Match Phase Frequency Bridge Seven.Smoothing Large

variable {P : ProbabilityMeasure ℝ} {n : ℕ} {u b s : ℝ}

def ratio (b : ℝ) := (b+4/5)/b
def coefficient (s : ℝ) := 36+12*s^2
def increment (b s : ℝ) := b/(b+4/5)^3 * coefficient s * s^3

lemma small_price (hb : 2 ≤ b) (hs : 0 ≤ s) :
    (b*(scale b*s)^3/6)^2 + ((scale b*s)^4/8)^2 ≤ (increment b s)^2 := by
  have hp : 0 < b := by linarith
  have hq : 28/5 ≤ b*(b+4/5) := by nlinarith
  have he : 162^2 ≤ 864*(b*(b+4/5))^2 := by
    linarith only [pow_le_pow_left₀ (by norm_num) hq 2]
  have hi := mul_le_mul_of_nonneg_right he (sq_nonneg s)
  have hj : 0 ≤ (12*s^2*(b*(b+4/5)))^2 := sq_nonneg _
  unfold increment scale coefficient
  rcases hs.eq_or_lt with rfl|hs
  · norm_num
  field_simp
  linarith only [hi,hj]

lemma increment_pos (hb : 2 ≤ b) (hs : 0 < s) : 0 < increment b s := by
  have : 0 < b := by linarith
  unfold increment coefficient
  positivity

lemma price (hP : StandardizedLaw P) (hb : 2 ≤ ρ P) (hs : 0 < s) :
    ‖marginalCharFun P (scale (ρ P)*s) - (exp (-(scale (ρ P)*s)^2/2) : ℂ)‖ ≤
      increment (ρ P) s := by
  have he := (quadratic_distance hP (mul_pos (scale_pos hb) hs).le).trans (small_price hb hs.le)
  exact le_of_sq_le_sq he (increment_pos hb hs).le

lemma price_eq (n : ℕ) (hb : 2 ≤ b) (s : ℝ) :
    ratio b * increment b s * n = coefficient s * (parameter n b * s)^2 * s := by
  have : 0 < b := by linarith
  unfold ratio increment parameter
  rw [mul_pow (√n/(b+4/5)),div_pow,sq_sqrt (by positivity)]
  field_simp

lemma ratio_cap (hb : 2 ≤ b) : ratio b ≤ 1.4 := by
  rw [ratio,div_le_iff₀ (by linarith : 0 < b)]
  linarith

lemma ratio_low (hb : 2 ≤ b) (hn : 19 ≤ n) (ha : parameter n b ≤ 1.4) :
    ratio b ≤ 1.35 := by
  rw [parameter,div_le_iff₀ (by linarith : 0 < b+4/5)] at ha
  have hi : 4.35 ≤ √n := Real.le_sqrt_of_sq_le (by
    linarith only [show (19:ℝ) ≤ n by exact_mod_cast hn])
  rw [ratio,div_le_iff₀ (by linarith : 0 < b)]
  linarith

end Zolotarev.Span
