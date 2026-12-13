module

public import Proof.Zolotarev.CubicBudget

@[expose] public section

/-!
Comparison between the third moment in noise units and the usual
standardized third moment. All powers with exponent 3/2 are expressed
using the nonnegative square root.
-/

noncomputable section
namespace Zolotarev.Cut

open MeasureTheory Set Real

variable {v l w s t τ p A B C : ℝ}

def scales (v : ℝ) := (√v)^3

def binaryThird (p : ℝ) := (1-2*p*(1-p))/√(p*(1-p))

lemma scale_nonneg (v : ℝ) : 0 ≤ scales v := pow_nonneg (sqrt_nonneg _) _

lemma scale_mul (hv : 0 ≤ v) (w : ℝ) : scales (v*w) = scales v*scales w := by
  rw [scales,sqrt_mul hv,mul_pow,scales,scales]

lemma scaled_growth (ht : 0 ≤ t) : scales (1+t) ≤ 1+(3/2+3*t/8)*t := by
  let r := √(1+t)
  have he : r^2=1+t := sq_sqrt (by positivity)
  have hr : 1 ≤ r := le_of_sq_le_sq (by linarith) (sqrt_nonneg _)
  have hh : 0 ≤ (r-1)^3*(3*r+1) :=
    mul_nonneg (pow_nonneg (sub_nonneg.mpr hr) _) (by linarith)
  change r^3 ≤ _
  rw [show t = r^2-1 by linarith]
  linarith

lemma scale_ratio (hv : 0 < v) (hs : 0 ≤ s) :
    scales (v+s)/√v = v*scales (1+s/v) := by
  have he : v+s = v*(1+s/v) := by field_simp
  rw [he,scale_mul hv.le]
  unfold scales
  have hh := sqrt_pos.mpr hv
  field_simp
  rw [sq_sqrt hv.le]

lemma rate_bound (hτ : τ ∈ Ioo (0:ℝ) 1) (hl : l ≤ v) (hv : v ≤ 1/2)
    (ht : t ≤ τ/(1-τ)) :
    (1-2*v)*(3/2+3*t/8) ≤ (1-2*l)*(3/2+3*τ/(8*(1-τ))) := by
  have hu : 0 ≤ τ/(1-τ) := div_nonneg hτ.1.le (sub_nonneg.mpr hτ.2.le)
  rw [show 3*τ/(8*(1-τ)) = 3*(τ/(1-τ))/8 by rw [div_mul_eq_div_div]; ring]
  exact (mul_le_mul_of_nonneg_left (show 3/2+3*t/8 ≤ 3/2+3*(τ/(1-τ))/8 by linarith)
    (by linarith : 0 ≤ 1-2*v)).trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))

lemma binary_growth (hv : 0 < v) (hv' : v ≤ 1/2) (hs : 0 ≤ s)
    (hB : (1-2*v)*(3/2+3*(s/v)/8) ≤ B) :
    scales (v+s)*((1-2*v)/√v) ≤ v*(1-2*v)+B*s := by
  rw [show scales (v+s)*((1-2*v)/√v) = scales (v+s)/√v*(1-2*v) by ring,
    scale_ratio hv hs]
  have hl := scaled_growth (div_nonneg hs hv.le)
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl hv.le)
    (sub_nonneg.mpr (show 2*v ≤ 1 by linarith))
  refine hh.trans ?_
  rw [show v*(1+(3/2+3*(s/v)/8)*(s/v))*(1-2*v) =
      v*(1-2*v)+(1-2*v)*(3/2+3*(s/v)/8)*s by field_simp]
  exact add_le_add_right (mul_le_mul_of_nonneg_right hB hs) _

lemma scale_factor (hτ : τ ∈ Ioo (0:ℝ) 1)
    (hu : s ≤ v*(τ/(1-τ))) (hA : A ≤ 99/100*scales (1-τ)) (hC : 99/100 ≤ C) :
    A*scales (v+s) ≤ C*scales v := by
  have ht := sub_pos.mpr hτ.2
  have hx : (1-τ)*(v+s) ≤ v := by
    rw [← mul_div_assoc,le_div_iff₀ ht] at hu
    linarith
  refine (mul_le_mul_of_nonneg_right hA (scale_nonneg _)).trans ?_
  rw [mul_assoc,← scale_mul ht.le]
  exact mul_le_mul hC (pow_le_pow_left₀ (sqrt_nonneg _) (sqrt_le_sqrt hx) 3)
    (scale_nonneg _) (by linarith)

end Zolotarev.Cut
