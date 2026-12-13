module

public import Proof.LargeScale

@[expose] public section

noncomputable section
namespace Zolotarev.Large
open MeasureTheory Set Real BerryEsseen Match Phase Frequency Bridge Seven.Smoothing

def low (l s : ℝ) :=
  poleCap s * (37*(l*s)^2) * kernel l s + (1-s) * √(1+cubic s^2) * normal l s
def high (l s : ℝ) := kernelCap (1-s) * kernel l s
def tail (l : ℝ) := exp (-(2.5*l^2)) * (1/(15*l^2))

variable {b s : ℝ} {n : ℕ}

lemma price (hb : 1000 ≤ b) (hs : s ∈ Ioo 0 τ) (n : ℕ) :
    (b*(scale b*s)^3/6+(scale b*s)^4/8) * n * 1.01 ≤ 37*(parameter n b*s)^2*s := by
  have hp := hs.1
  have hb' : 0 < b := by linarith
  have he : 1.01*(36*b*(b+4/5)+162*s) ≤ 37*(b+4/5)^2 := by
    nlinarith [hs.2,show τ=3/8 from rfl]
  rw [parameter,mul_pow (√n/(b+4/5)),div_pow,sq_sqrt (by positivity),scale]
  field_simp
  nlinarith only [he,mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (n:ℝ))]

lemma cost_le (hn : 0 < n) (hb : 1000 ≤ b) (hs : s ∈ Ioo 0 τ) :
    cost n b s ≤ 37*(parameter n b*s)^2*s*kernel (parameter n b) s := by
  have hp := hs.1
  have hb' : 0 < b := by linarith
  apply (mul_le_mul_of_nonneg_left (series_bound hn hb hs)
    (show 0 ≤ b*(scale b*s)^3/6+(scale b*s)^4/8 by unfold scale;positivity)).trans
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (price hb hs n) (exp_pos _).le

lemma bound_low (hn : 0 < n) (hb : 1000 ≤ b) (hs : s ∈ Ioo 0 τ) :
    lo n b s ≤ low (parameter n b) s := by
  unfold lo low
  rw [normal_eq]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right (normalK hs) (exp_pos _).le)
  apply (mul_le_mul_of_nonneg_left (cost_le hn hb hs) (norm_nonneg _)).trans
  have hh := mul_le_mul_of_nonneg_right (lowK hs)
    (show 0 ≤ 37*(parameter n b*s)^2*kernel (parameter n b) s by unfold kernel;positivity)
  linarith only [hh]

lemma bound_high (n : ℕ) (b : ℝ) (hs : s ∈ Ioo τ 1) :
    hi n b s ≤ high (parameter n b) s := by
  have hh := highK hs
  rw [hi,high,← kernel_eq]
  exact mul_le_mul hh (pow_le_pow_left₀ (sqrt_nonneg _) (cap_exp b s) n)
    (by unfold modCap;positivity) ((norm_nonneg _).trans hh)

lemma bound_tail (hn : 0 < n) (hb : 1000 ≤ b) :
    endCost n b ≤ tail (parameter n b) := by
  have hb' : 0 < b := by linarith
  have hl : 0 < parameter n b := by unfold parameter;positivity
  let a := n*scale b^2*τ^2/2
  have ha : a = 81/32*(parameter n b)^2 := by
    unfold a parameter scale τ
    rw [div_pow (√n),sq_sqrt (by positivity)]
    field_simp
    ring
  have hp : 0 < a := by rw [ha];positivity
  have he : 15*(parameter n b)^2 ≤ a*(2*π) := by
    rw [ha]
    nlinarith only [mul_le_mul_of_nonneg_right (show 3 ≤ π by linarith [pi_gt_d2])
      (sq_nonneg (parameter n b)),sq_nonneg (parameter n b)]
  change exp (-a)*(1/a-1/(a+1)^2)/(2*π) ≤ _
  rw [mul_div_assoc,tail]
  have hs : 1/(a+1)^2 ≤ 1/a :=
    one_div_le_one_div_of_le hp (by nlinarith)
  refine mul_le_mul ?_ ?_ (div_nonneg (sub_nonneg.mpr hs) (by positivity)) (by positivity)
  · rw [exp_le_exp,ha]
    nlinarith [sq_nonneg (parameter n b)]
  · apply (div_le_div_of_nonneg_right (sub_le_self (1/a) (by positivity : 0 ≤ 1/(a+1)^2))
      (by positivity : 0 ≤ 2*π)).trans
    rw [div_div]
    exact one_div_le_one_div_of_le (by positivity) he

end Zolotarev.Large
