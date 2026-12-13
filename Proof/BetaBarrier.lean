module

public import Proof.BetaRational

@[expose] public section

/-! The derivative comparison for the trial point p-y/(1+m y)
reduces to a cubic in m. The two barriers have the same value at
the center. The upper one is affine in the entropy. -/
noncomputable section
namespace Zolotarev.Beta
open Set Real

namespace Bias
variable (b : Bias) {x y : ℝ}

def m := 2*b.d/(3*b.v)
def F (a : ℝ) := a*(1+b.d*a-b.v*a^2)
def slope := 2/5*b.F b.m
def trial (y : ℝ) := b.m+b.slope*b.D y

lemma m_eq : 3*b.v*b.m = 2*b.d := by
  unfold m
  have := b.vpos
  field_simp

lemma m_nn : 0 ≤ b.m := by
  have := b.vpos
  have := b.dnn
  unfold m
  positivity

lemma F_eq : b.F b.m = b.m*(1+b.d*b.m/3) := by
  unfold F
  linear_combination -(b.m^2/3)*b.m_eq

lemma slope_nn : 0 ≤ b.slope := by
  have := b.m_nn
  have := b.dnn
  rw [slope,F_eq]
  positivity

lemma shift_F (h : ℝ) : b.F (b.m+h) = b.F b.m+h-b.d*h^2-b.v*h^3 := by
  unfold F
  linear_combination -(b.m*h+h^2)*b.m_eq

lemma trial_nn (hy : y ∈ Ico 0 b.q) : 0 ≤ b.trial y :=
  add_nonneg b.m_nn (mul_nonneg b.slope_nn (b.right_nn hy.1 hy.2))

lemma F_trial (hy : y ∈ Ico 0 b.q) :
    b.F (b.trial y) ≤ (5/2+b.D y)*b.slope := by
  have hi := mul_nonneg b.slope_nn (b.right_nn hy.1 hy.2)
  rw [trial,shift_F]
  linarith only [mul_nonneg b.dnn (sq_nonneg (b.slope*b.D y)),
    mul_nonneg b.vpos.le (pow_nonneg hi 3),show b.slope=2/5*b.F b.m from rfl]

def test (y a k : ℝ) := (3*b.v*a-2*b.d)*(1+a*y)+(k-b.F a)*y^2

lemma lower_sign (y : ℝ) : b.test y b.m 0 ≤ 0 := by
  rw [test,m_eq]
  have hi : 0 ≤ b.F b.m := by
    rw [F_eq]
    have := b.m_nn
    have := b.dnn
    positivity
  linarith only [mul_nonneg hi (sq_nonneg y)]

theorem upper_sign (hy : y ∈ Ico 0 b.q) : 0 ≤ b.test y (b.trial y) b.slope := by
  have he : 3*b.v*b.trial y-2*b.d = 3*b.v*b.slope*b.D y := by
    unfold trial
    linarith only [b.m_eq]
  have hh : b.Q y+y^2 ≤ 3*b.v*(1+b.trial y*y) := by
    rw [Q,trial]
    linarith only [congrArg (fun z : ℝ => z*y) b.m_eq,
      mul_nonneg (mul_nonneg b.vpos.le b.slope_nn) (mul_nonneg (b.right_nn hy.1 hy.2) hy.1)]
  have hi := (mul_le_mul_of_nonneg_right hh (b.right_nn hy.1 hy.2))
  have hu : (3/2+b.D y)*y^2 ≤ 3*b.v*(1+b.trial y*y)*b.D y := by
    linarith only [hi,b.rational hy]
  rw [test,he]
  linarith only [mul_le_mul_of_nonneg_right hu b.slope_nn,
    mul_le_mul_of_nonneg_right (b.F_trial hy) (sq_nonneg y)]

end Bias
end Zolotarev.Beta
