module

public import Proof.CentralReduction
public import Proof.Zolotarev.Scale

@[expose] public section

/-!
The leading term in units of the period divided by √(2π).
A single Gaussian comparison works for both signs of the skewness.
-/
noncomputable section
namespace Zolotarev.Central
open MeasureTheory Real Set Match Frequency Cut Bridge BerryEsseen

def shape (u x : ℝ) : ℝ := exp (-(x^2/2)) * (3+(1-2*u)*(1-x^2))/6

def optimum : ℝ := (3+√10)/6

lemma optimum_gt : 1 < optimum := by
  unfold optimum
  have hh : (3.1:ℝ) ≤ √10 := Real.le_sqrt_of_sq_le (by norm_num)
  linarith

lemma optimum_eq : optimum = normalScale * esseenConstant := by
  unfold optimum esseenConstant normalScale
  field_simp

lemma shape_zero (u : ℝ) : shape u 0 = (2-u)/3 := by
  simp only [shape, sq, zero_mul, zero_div, neg_zero, exp_zero]
  ring

lemma shape_max {u : ℝ} (hu : u ≤ 1) (x : ℝ) : shape u x ≤ shape u 0 := by
  rw [shape_zero,shape,exp_neg,inv_mul_eq_div,div_div,div_le_iff₀ (by positivity)]
  have he := mul_le_mul_of_nonneg_left (add_one_le_exp (x^2/2)) (show 0 ≤ 2-u by linarith)
  nlinarith only [he,mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg x)]

/-- Completion of the square, with exactly the same coefficient for every law. -/
lemma deficit (u : ℝ) :
    optimum * (u^2+(1-u)^2) - shape u 0 = 2*optimum*(u-peak)^2 := by
  rw [shape_zero, optimum, peak]
  have h : √(10:ℝ)^2 = 10 := Real.sq_sqrt (by norm_num)
  ring_nf
  simp only [show √(10:ℝ)^3 = √10 * 10 by rw [pow_succ',h],h]
  ring

lemma shape_drop {u x : ℝ} (hu : u ≤ 0.43) (hx : 0.04 ≤ |x|) :
    shape u x ≤ shape u 0 - 0.0001 := by
  rw [shape_zero,shape,exp_neg,inv_mul_eq_div,div_div,div_le_iff₀ (by positivity)]
  have hx2 : (0.04:ℝ)^2 ≤ x^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (by norm_num) hx 2
  have he : 1.0008 ≤ exp (x^2/2) := by linarith [add_one_le_exp (x^2/2)]
  nlinarith only [hu,mul_le_mul_of_nonneg_left he (show 0 ≤ (2-u)/3-0.0001 by linarith),
    mul_nonneg (show 0 ≤ 1-2*u by linarith) (sq_nonneg x)]

end Zolotarev.Central
